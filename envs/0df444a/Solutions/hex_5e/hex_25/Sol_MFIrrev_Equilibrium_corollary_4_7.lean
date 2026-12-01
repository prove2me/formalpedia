-- Prove2me | solution 1 for MFIrrev.Equilibrium.corollary_4_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:50:44.645346+00:00
-- url     : https://prove2.me/submissions/2294438a-188a-45a7-ae5c-c7dbade5ab66
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_a9.hex_08.Thm_MFIrrev_Equilibrium_proposition_4_6
import Theorems.hex_d3.hex_b6.Thm_MFIrrev_Equilibrium_PiCDF_monotone_nonneg

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Interval

namespace MFIrrevC47

open MFIrrev.Equilibrium

/-- Weak limits are unique. -/
lemma limitLaw_unique (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (x : ℝ) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (μ μ' : Measure (ℝ × Fin 2))
    (h : HasLimitLaw m P S x i I μ) (h' : HasLimitLaw m P S x i I μ') : μ = μ' := by
  obtain ⟨hμ, hl⟩ := h
  obtain ⟨hμ', hl'⟩ := h'
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure
    (fun f => tendsto_nhds_unique (hl f) (hl' f))

/-- The regime-`j` marginal of `μ` on the capacity axis. -/
noncomputable def marg (μ : Measure (ℝ × Fin 2)) (j : Fin 2) : Measure ℝ :=
  Measure.map Prod.fst (μ.restrict {z | z.2 = j})

lemma meas_set (j : Fin 2) : MeasurableSet {z : ℝ × Fin 2 | z.2 = j} :=
  measurable_snd (measurableSet_singleton j)

lemma marg_apply (μ : Measure (ℝ × Fin 2)) (j : Fin 2) (s : Set ℝ) (hs : MeasurableSet s) :
    marg μ j s = μ (s ×ˢ {j}) := by
  rw [marg, Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  congr 1

lemma ite_eq_indicator (j : Fin 2) :
    (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) = {z | z.2 = j}.indicator Prod.fst := by
  ext z; simp [Set.indicator_apply]

lemma integrable_iff (μ : Measure (ℝ × Fin 2)) (j : Fin 2) :
    Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ↔
      Integrable (fun y : ℝ => y) (marg μ j) := by
  rw [ite_eq_indicator, integrable_indicator_iff (meas_set j), marg,
    integrable_map_measure (g := fun y : ℝ => y) aestronglyMeasurable_id
      measurable_fst.aemeasurable]
  rfl

lemma integral_eq (μ : Measure (ℝ × Fin 2)) (j : Fin 2) :
    ∫ z, (if z.2 = j then z.1 else 0) ∂μ = ∫ y, y ∂(marg μ j) := by
  rw [ite_eq_indicator, integral_indicator (meas_set j), marg,
    integral_map (f := fun y : ℝ => y) measurable_fst.aemeasurable aestronglyMeasurable_id]

/-- Mean of a finite measure on `(0,∞)` from its CDF (layer-cake formula). -/
lemma mean_of_cdf (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℝ → ℝ) (L : ℝ)
    (hν0 : ν (Iic 0) = 0) (hF : ∀ y, 0 < y → ν (Iic y) = ENNReal.ofReal (F y))
    (hF0 : ∀ y, 0 ≤ F y) (hlim : Tendsto F atTop (𝓝 L))
    (hint : IntegrableOn (fun t => L - F t) (Ioi 0)) :
    Integrable (fun y : ℝ => y) ν ∧ ∫ y, y ∂ν = ∫ t in Ioi 0, (L - F t) := by
  -- total mass
  have huniv : ν univ = ENNReal.ofReal L := by
    have h1 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ν (⋃ n : ℕ, Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop (fun a b hab => Iic_subset_Iic.2 (by exact_mod_cast hab))
    have hU : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      apply eq_univ_of_forall; intro y
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [hU] at h1
    have h2 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ENNReal.ofReal L)) := by
      have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (F n)) atTop (𝓝 (ENNReal.ofReal L)) :=
        (ENNReal.continuous_ofReal.tendsto L).comp (hlim.comp tendsto_natCast_atTop_atTop)
      apply h3.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hF n (by exact_mod_cast hn)]
    exact tendsto_nhds_unique h1 h2
  have hL0 : 0 ≤ L := ge_of_tendsto' hlim hF0
  have hFL : ∀ t, 0 < t → F t ≤ L := by
    intro t ht
    have : ν (Iic t) ≤ ν univ := measure_mono (subset_univ _)
    rw [hF t ht, huniv] at this
    exact (ENNReal.ofReal_le_ofReal_iff hL0).1 this
  have hIoi : ∀ t, 0 < t → ν (Ioi t) = ENNReal.ofReal (L - F t) := by
    intro t ht
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), huniv, hF t ht,
      ENNReal.ofReal_sub _ (hF0 t)]
  have hpos : ∀ᵐ y ∂ν, 0 < y := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 < a} = Iic 0 := by ext; simp
    rw [this, hν0]
  have hlc := lintegral_eq_lintegral_meas_lt ν (f := fun y : ℝ => y)
    (hpos.mono fun y hy => hy.le) aemeasurable_id
  have hlc2 : ∫⁻ t in Ioi 0, ν {a : ℝ | t < a} = ∫⁻ t in Ioi 0, ENNReal.ofReal (L - F t) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact hIoi t ht
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => L - F t := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => sub_nonneg.2 (hFL t ht)
  have hval : ∫⁻ y, ENNReal.ofReal y ∂ν = ENNReal.ofReal (∫ t in Ioi 0, (L - F t)) := by
    rw [hlc, hlc2, ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint' : Integrable (fun y : ℝ => y) ν := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hpos.mono fun y hy => hy.le), hval]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hpos.mono fun y hy => hy.le) aestronglyMeasurable_id,
    hval, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]


lemma exp_log_eq (α t a : ℝ) (ht : 0 < t) (ha : 0 < a) :
    Real.exp (α * (Real.log t - Real.log a)) = (a ^ α)⁻¹ * t ^ α := by
  rw [← Real.log_div ht.ne' ha.ne', mul_comm, ← Real.rpow_def_of_pos (div_pos ht ha),
    Real.div_rpow ht.le ha.le]
  ring

lemma tail_int (c1 c2 θ1 θ2 a : ℝ) (ha : 0 < a) (h1 : θ1 < -1) (h2 : θ2 < -1) :
    IntegrableOn (fun t : ℝ => c1 * t ^ θ1 + c2 * t ^ θ2) (Ioi a) ∧
      ∫ t in Ioi a, (c1 * t ^ θ1 + c2 * t ^ θ2)
        = c1 * (-a ^ (θ1 + 1) / (θ1 + 1)) + c2 * (-a ^ (θ2 + 1) / (θ2 + 1)) := by
  have i1 := (integrableOn_Ioi_rpow_of_lt h1 ha).const_mul c1
  have i2 := (integrableOn_Ioi_rpow_of_lt h2 ha).const_mul c2
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt h1 ha,
    integral_Ioi_rpow_of_lt h2 ha]

lemma mid_int (π c1 c2 α1 α2 a b : ℝ) (ha : 0 < a) (hab : a < b) (h1 : α1 ≠ -1)
    (h2 : α2 ≠ -1) :
    IntegrableOn (fun t : ℝ => π - c1 * t ^ α1 - c2 * t ^ α2) (Ioo a b) ∧
      ∫ t in Ioo a b, (π - c1 * t ^ α1 - c2 * t ^ α2)
        = π * (b - a) - c1 * ((b ^ (α1 + 1) - a ^ (α1 + 1)) / (α1 + 1))
          - c2 * ((b ^ (α2 + 1) - a ^ (α2 + 1)) / (α2 + 1)) := by
  have h0 : (0 : ℝ) ∉ [[a, b]] := by
    rw [uIcc_of_le hab.le]; intro h; linarith [h.1]
  have ii1 : IntervalIntegrable (fun t : ℝ => t ^ α1) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have ii2 : IntervalIntegrable (fun t : ℝ => t ^ α2) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hI : IntervalIntegrable (fun t : ℝ => π - c1 * t ^ α1 - c2 * t ^ α2) volume a b :=
    (intervalIntegrable_const.sub (ii1.const_mul c1)).sub (ii2.const_mul c2)
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hI).mono_set
    Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii1.const_mul c1))
      (ii2.const_mul c2),
    intervalIntegral.integral_sub intervalIntegrable_const (ii1.const_mul c1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨h1, h0⟩),
    integral_rpow (Or.inr ⟨h2, h0⟩), smul_eq_mul]
  ring


lemma calc0 (a0 a1 αp αm θ1 θ2 A1 A2 B1 B2 π1 : ℝ) (ha0 : 0 < a0) (ha01 : a0 < a1)
    (hαp : αp ≠ -1) (hαm : αm ≠ -1) (hθ1 : θ1 < -1) (hθ2 : θ2 < -1)
    (e1 : A1 + A2 = 0)
    (e2 : Real.exp (αp * (Real.log a1 - Real.log a0)) * A1
      + Real.exp (αm * (Real.log a1 - Real.log a0)) * A2 - B1 - B2 = π1)
    (F : ℝ → ℝ)
    (hF : ∀ t, F t = if Real.log t ≤ Real.log a0 then 0
      else if Real.log t < Real.log a1 then
        A1 * Real.exp (αp * (Real.log t - Real.log a0)) + A2 * Real.exp (αm * (Real.log t - Real.log a0))
      else B1 * Real.exp (θ1 * (Real.log t - Real.log a1))
        + B2 * Real.exp (θ2 * (Real.log t - Real.log a1)) + π1) :
    IntegrableOn (fun t => π1 - F t) (Ioi 0) ∧
      ∫ t in Ioi 0, (π1 - F t) =
        A1 * αp * a0 / (1 + αp) * ((a1 / a0) ^ (1 + αp) - 1)
        + A2 * αm * a0 / (1 + αm) * ((a1 / a0) ^ (1 + αm) - 1)
        - B1 * θ1 * a1 / (1 + θ1) - B2 * θ2 * a1 / (1 + θ2) := by
  have ha1 : 0 < a1 := ha0.trans ha01
  have hl01 : Real.log a0 < Real.log a1 := Real.log_lt_log ha0 ha01
  have P1 : EqOn (fun t => π1 - F t) (fun _ => π1) (Ioc 0 a0) := by
    intro t ht
    simp only
    rw [hF, if_pos (Real.log_le_log ht.1 ht.2)]; ring
  have P2 : EqOn (fun t => π1 - F t)
      (fun t => π1 - A1 * (a0 ^ αp)⁻¹ * t ^ αp - A2 * (a0 ^ αm)⁻¹ * t ^ αm) (Ioo a0 a1) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    simp only
    rw [hF, if_neg (not_le.2 (Real.log_lt_log ha0 ht.1)), if_pos (Real.log_lt_log ht0 ht.2),
      exp_log_eq _ _ _ ht0 ha0, exp_log_eq _ _ _ ht0 ha0]
    ring
  have P3 : EqOn (fun t => π1 - F t)
      (fun t => (-B1 * (a1 ^ θ1)⁻¹) * t ^ θ1 + (-B2 * (a1 ^ θ2)⁻¹) * t ^ θ2) (Ici a1) := by
    intro t ht
    have ht' : a1 ≤ t := ht
    have ht0 : 0 < t := ha1.trans_le ht'
    have hl : Real.log a1 ≤ Real.log t := Real.log_le_log ha1 ht'
    simp only
    rw [hF, if_neg (by linarith), if_neg (not_lt.2 hl), exp_log_eq _ _ _ ht0 ha1,
      exp_log_eq _ _ _ ht0 ha1]
    ring
  have hmid := mid_int π1 (A1 * (a0 ^ αp)⁻¹) (A2 * (a0 ^ αm)⁻¹) αp αm a0 a1 ha0 ha01 hαp hαm
  have htail := tail_int (-B1 * (a1 ^ θ1)⁻¹) (-B2 * (a1 ^ θ2)⁻¹) θ1 θ2 a1 ha1 hθ1 hθ2
  have I1 : IntegrableOn (fun t => π1 - F t) (Ioc 0 a0) :=
    ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun P1.symm
      measurableSet_Ioc
  have I2 : IntegrableOn (fun t => π1 - F t) (Ioo a0 a1) :=
    hmid.1.congr_fun P2.symm measurableSet_Ioo
  have I3 : IntegrableOn (fun t => π1 - F t) (Ici a1) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 htail.1).congr_fun P3.symm measurableSet_Ici
  have hU : Ioi (0 : ℝ) = Ioc 0 a0 ∪ (Ioo a0 a1 ∪ Ici a1) := by
    rw [Ioo_union_Ici_eq_Ioi ha01, Ioc_union_Ioi_eq_Ioi ha0.le]
  have hd1 : Disjoint (Ioc (0 : ℝ) a0) (Ioo a0 a1 ∪ Ici a1) := by
    rw [Ioo_union_Ici_eq_Ioi ha01]
    exact Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
  have hd2 : Disjoint (Ioo a0 a1) (Ici a1) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_lt.2 h2)
  refine ⟨by rw [hU]; exact I1.union (I2.union I3), ?_⟩
  rw [hU, setIntegral_union hd1 (measurableSet_Ioo.union measurableSet_Ici) I1 (I2.union I3),
    setIntegral_union hd2 measurableSet_Ici I2 I3, setIntegral_congr_fun measurableSet_Ioc P1,
    setIntegral_congr_fun measurableSet_Ioo P2, setIntegral_congr_fun measurableSet_Ici P3,
    setIntegral_const, integral_Ici_eq_integral_Ioi, hmid.2, htail.2,
    Real.volume_real_Ioc_of_le ha0.le, smul_eq_mul]
  rw [exp_log_eq _ _ _ ha1 ha0, exp_log_eq _ _ _ ha1 ha0] at e2
  have hu := Real.rpow_pos_of_pos ha0 αp
  have hu' := Real.rpow_pos_of_pos ha0 αm
  have hw1 := Real.rpow_pos_of_pos ha1 θ1
  have hw2 := Real.rpow_pos_of_pos ha1 θ2
  rw [Real.rpow_add_one ha1.ne', Real.rpow_add_one ha0.ne', Real.rpow_add_one ha1.ne',
    Real.rpow_add_one ha0.ne', Real.rpow_add_one ha1.ne', Real.rpow_add_one ha1.ne',
    add_comm 1 αp, add_comm 1 αm, Real.rpow_add_one (div_pos ha1 ha0).ne',
    Real.rpow_add_one (div_pos ha1 ha0).ne', Real.div_rpow ha1.le ha0.le,
    Real.div_rpow ha1.le ha0.le]
  have h1 : αp + 1 ≠ 0 := fun h => hαp (by linarith)
  have h2 : αm + 1 ≠ 0 := fun h => hαm (by linarith)
  have h3 : θ1 + 1 ≠ 0 := by intro h; linarith
  have h4 : θ2 + 1 ≠ 0 := by intro h; linarith
  have h1' : 1 + θ1 ≠ 0 := by intro h; linarith
  have h2' : 1 + θ2 ≠ 0 := by intro h; linarith
  rw [← sub_eq_zero]
  have key : ∀ L R : ℝ, L - R = a0 * (A1 + A2)
      - a1 * ((a0 ^ αp)⁻¹ * a1 ^ αp * A1 + (a0 ^ αm)⁻¹ * a1 ^ αm * A2 - B1 - B2 - π1) →
      L - R = 0 := by
    intro L R h; rw [h, e1, e2]; ring
  apply key
  field_simp
  ring

lemma calc1 (a1 θ1 θ2 B1 B2 f1 f2 π2 : ℝ) (ha1 : 0 < a1) (hθ1 : θ1 < -1) (hθ2 : θ2 < -1)
    (e4 : f1 * B1 + f2 * B2 = π2) (F : ℝ → ℝ)
    (hF : ∀ t, F t = if Real.log t ≤ Real.log a1 then 0
      else -B1 * f1 * Real.exp (θ1 * (Real.log t - Real.log a1))
        - B2 * f2 * Real.exp (θ2 * (Real.log t - Real.log a1)) + π2) :
    IntegrableOn (fun t => π2 - F t) (Ioi 0) ∧
      ∫ t in Ioi 0, (π2 - F t) =
        (B1 * θ1 * f1 / (1 + θ1) + B2 * θ2 * f2 / (1 + θ2)) * a1 := by
  have P1 : EqOn (fun t => π2 - F t) (fun _ => π2) (Ioc 0 a1) := by
    intro t ht
    simp only
    rw [hF, if_pos (Real.log_le_log ht.1 ht.2)]; ring
  have P3 : EqOn (fun t => π2 - F t)
      (fun t => (B1 * f1 * (a1 ^ θ1)⁻¹) * t ^ θ1 + (B2 * f2 * (a1 ^ θ2)⁻¹) * t ^ θ2) (Ioi a1) := by
    intro t ht
    have ht' : a1 < t := ht
    have ht0 : 0 < t := ha1.trans ht'
    simp only
    rw [hF, if_neg (not_le.2 (Real.log_lt_log ha1 ht')), exp_log_eq _ _ _ ht0 ha1,
      exp_log_eq _ _ _ ht0 ha1]
    ring
  have htail := tail_int (B1 * f1 * (a1 ^ θ1)⁻¹) (B2 * f2 * (a1 ^ θ2)⁻¹) θ1 θ2 a1 ha1 hθ1 hθ2
  have I1 : IntegrableOn (fun t => π2 - F t) (Ioc 0 a1) :=
    ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun P1.symm
      measurableSet_Ioc
  have I3 : IntegrableOn (fun t => π2 - F t) (Ioi a1) :=
    htail.1.congr_fun P3.symm measurableSet_Ioi
  have hU : Ioi (0 : ℝ) = Ioc 0 a1 ∪ Ioi a1 := (Ioc_union_Ioi_eq_Ioi ha1.le).symm
  have hd : Disjoint (Ioc (0 : ℝ) a1) (Ioi a1) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
  refine ⟨by rw [hU]; exact I1.union I3, ?_⟩
  rw [hU, setIntegral_union hd measurableSet_Ioi I1 I3, setIntegral_congr_fun measurableSet_Ioc P1,
    setIntegral_congr_fun measurableSet_Ioi P3, setIntegral_const, htail.2,
    Real.volume_real_Ioc_of_le ha1.le, smul_eq_mul, Real.rpow_add_one ha1.ne',
    Real.rpow_add_one ha1.ne']
  have hw1 := Real.rpow_pos_of_pos ha1 θ1
  have hw2 := Real.rpow_pos_of_pos ha1 θ2
  have h3 : θ1 + 1 ≠ 0 := by intro h; linarith
  have h4 : θ2 + 1 ≠ 0 := by intro h; linarith
  have h1' : 1 + θ1 ≠ 0 := by intro h; linarith
  have h2' : 1 + θ2 ≠ 0 := by intro h; linarith
  rw [← sub_eq_zero]
  have key : ∀ L R : ℝ, L - R = a1 * (π2 - f1 * B1 - f2 * B2) → L - R = 0 := by
    intro L R h; rw [h, ← e4]; ring
  apply key
  field_simp
  ring


lemma alphaPlus_pos (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    0 < alphaPlus m := by
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hB0 : 0 < m.δ + m.σ 0 ^ 2 / 2 := by positivity
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  have hR0 := Real.sqrt_nonneg ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
  have hRB : m.δ + m.σ 0 ^ 2 / 2 < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) := by
    have : (m.δ + m.σ 0 ^ 2 / 2) ^ 2
        < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2 := by
      rw [hR2]; have := mul_pos (mul_pos two_pos hs) hp0; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0 this
  unfold alphaPlus; exact div_pos (by linarith) hs

lemma alphaMinus_ne (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    alphaMinus m ≠ -1 := by
  intro h
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  unfold alphaMinus at h
  rw [div_eq_iff hs.ne'] at h
  have hR : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
      = m.σ 0 ^ 2 - (m.δ + m.σ 0 ^ 2 / 2) := by linarith
  rw [hR] at hR2
  nlinarith

lemma tendsto_exp_tail (θ c : ℝ) (hθ : θ < 0) :
    Tendsto (fun y : ℝ => Real.exp (θ * (Real.log y - c))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y - c) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-c) Real.tendsto_log_atTop
  exact Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg hθ)

theorem main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha0 : 0 < a 0) (ha01 : a 0 < a 1)
    (θ1 θ2 : ℝ) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0) (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (A1 A2 B1 B2 : ℝ)
    (hsys : Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2)
    (hsys_unique : ∀ A1' A2' B1' B2' : ℝ,
      Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2)
    (x : ℝ) (hx : 0 < x) (i : Fin 2)
    (h1θ2 : 1 + θ2 < 0) :
    ∀ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ →
      (∀ j : Fin 2, Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ) ∧
      ∫ z, (if z.2 = 0 then z.1 else 0) ∂μ =
        A1 * alphaPlus m * a 0 / (1 + alphaPlus m) * ((a 1 / a 0) ^ (1 + alphaPlus m) - 1)
        + A2 * alphaMinus m * a 0 / (1 + alphaMinus m) * ((a 1 / a 0) ^ (1 + alphaMinus m) - 1)
        - B1 * θ1 * a 1 / (1 + θ1) - B2 * θ2 * a 1 / (1 + θ2) ∧
      ∫ z, (if z.2 = 1 then z.1 else 0) ∂μ =
        (B1 * θ1 * phi1i m θ1 / (1 + θ1) + B2 * θ2 * phi1i m θ2 / (1 + θ2)) * a 1 := by
  intro μ hμ
  obtain ⟨μ', hμ', hcdf, hzero⟩ := proposition_4_6 m hδ hσ hp P S hS a ha0 ha01 θ1 θ2 hθ12 hθ2
    hroot1 hroot2 A1 A2 B1 B2 hsys hsys_unique x hx i
  have hEq : μ' = μ := limitLaw_unique m P S x i _ μ' μ hμ' hμ
  subst hEq
  haveI : IsProbabilityMeasure μ' := hμ.1
  have ha1 : 0 < a 1 := ha0.trans ha01
  have hb : Real.log (a 0) < Real.log (a 1) := Real.log_lt_log ha0 ha01
  have hmono := PiCDF_monotone_nonneg m hδ hσ hp (Real.log (a 0)) (Real.log (a 1)) θ1 θ2
    A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys
  have hθ1' : θ1 < -1 := by linarith
  have hθ2' : θ2 < -1 := by linarith
  obtain ⟨e1, e2, e3, e4⟩ := hsys
  have hfin : ∀ j, IsFiniteMeasure (marg μ' j) := fun j => by unfold marg; infer_instance
  -- generic step from the CDF to the mean
  have step : ∀ j : Fin 2,
      IntegrableOn (fun t => piStat m j
        - PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log t) j) (Ioi 0) →
      Tendsto (fun t => PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2
        (Real.log t) j) atTop (𝓝 (piStat m j)) →
      Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ' ∧
        ∫ z, (if z.2 = j then z.1 else 0) ∂μ' = ∫ t in Ioi 0, (piStat m j
          - PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log t) j) := by
    intro j hint hlim
    haveI := hfin j
    have h := mean_of_cdf (marg μ' j)
      (fun t => PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log t) j)
      (piStat m j)
      (by rw [marg_apply μ' j _ measurableSet_Iic]; exact hzero j)
      (fun y hy => by rw [marg_apply μ' j _ measurableSet_Iic]; exact hcdf y hy j)
      (fun y => (hmono j).2 _) hlim hint
    exact ⟨(integrable_iff μ' j).2 h.1, by rw [integral_eq]; exact h.2⟩
  have c0 := calc0 (a 0) (a 1) (alphaPlus m) (alphaMinus m) θ1 θ2 A1 A2 B1 B2 (piStat m 0) ha0 ha01
    (by have := alphaPlus_pos m hδ (hσ 0) (hp 0).1; intro h; linarith)
    (alphaMinus_ne m hδ (hσ 0) (hp 0).1) hθ1' hθ2' e1 e2
    (fun t => PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log t) 0)
    (fun t => rfl)
  have c1 := calc1 (a 1) θ1 θ2 B1 B2 (phi1i m θ1) (phi1i m θ2) (piStat m 1) ha1 hθ1' hθ2' e4
    (fun t => PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log t) 1)
    (fun t => rfl)
  have lim0 : Tendsto (fun t => PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2
      (Real.log t) 0) atTop (𝓝 (piStat m 0)) := by
    have h := (((tendsto_exp_tail θ1 (Real.log (a 1)) (by linarith)).const_mul B1).add
      ((tendsto_exp_tail θ2 (Real.log (a 1)) hθ2).const_mul B2)).add_const (piStat m 0)
    simp only [mul_zero, add_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (a 1)] with y hy
    have hl : Real.log (a 1) < Real.log y := Real.log_lt_log ha1 hy
    show _ = if Real.log y ≤ Real.log (a 0) then 0 else if Real.log y < Real.log (a 1) then _ else _
    rw [if_neg (by linarith), if_neg (by linarith)]
  have lim1 : Tendsto (fun t => PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2
      (Real.log t) 1) atTop (𝓝 (piStat m 1)) := by
    have h := (((tendsto_exp_tail θ1 (Real.log (a 1)) (by linarith)).const_mul (-B1 * phi1i m θ1)).sub
      ((tendsto_exp_tail θ2 (Real.log (a 1)) hθ2).const_mul (B2 * phi1i m θ2))).add_const
        (piStat m 1)
    simp only [mul_zero, sub_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (a 1)] with y hy
    have hl : Real.log (a 1) < Real.log y := Real.log_lt_log ha1 hy
    show _ = if Real.log y ≤ Real.log (a 1) then 0 else _
    rw [if_neg (by linarith)]
  obtain ⟨i0, v0⟩ := step 0 c0.1 lim0
  obtain ⟨i1, v1⟩ := step 1 c1.1 lim1
  refine ⟨fun j => ?_, by rw [v0, c0.2], by rw [v1, c1.2]⟩
  fin_cases j
  · exact i0
  · exact i1

end MFIrrevC47

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha0 : 0 < a 0) (ha01 : a 0 < a 1)
    (θ1 θ2 : ℝ) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0) (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (A1 A2 B1 B2 : ℝ)
    (hsys : Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2)
    (hsys_unique : ∀ A1' A2' B1' B2' : ℝ,
      Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2)
    (x : ℝ) (hx : 0 < x) (i : Fin 2)
    (h1θ2 : 1 + θ2 < 0) :
    ∀ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ →
      (∀ j : Fin 2, Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ) ∧
      ∫ z, (if z.2 = 0 then z.1 else 0) ∂μ =
        A1 * alphaPlus m * a 0 / (1 + alphaPlus m) * ((a 1 / a 0) ^ (1 + alphaPlus m) - 1)
        + A2 * alphaMinus m * a 0 / (1 + alphaMinus m) * ((a 1 / a 0) ^ (1 + alphaMinus m) - 1)
        - B1 * θ1 * a 1 / (1 + θ1) - B2 * θ2 * a 1 / (1 + θ2) ∧
      ∫ z, (if z.2 = 1 then z.1 else 0) ∂μ =
        (B1 * θ1 * phi1i m θ1 / (1 + θ1) + B2 * θ2 * phi1i m θ2 / (1 + θ2)) * a 1 :=
  MFIrrevC47.main m hδ hσ hp P S hS a ha0 ha01 θ1 θ2 hθ12 hθ2 hroot1 hroot2 A1 A2 B1 B2 hsys
    hsys_unique x hx i h1θ2
