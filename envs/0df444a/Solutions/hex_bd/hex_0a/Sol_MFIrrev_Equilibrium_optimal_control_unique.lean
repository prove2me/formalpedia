-- Prove2me | solution 1 for MFIrrev.Equilibrium.optimal_control_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:16:17.654221+00:00
-- url     : https://prove2.me/submissions/bf2fa207-b062-493a-a001-fdb8ee9c1359

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevOCU
open MFIrrev.Equilibrium

/-- right grid point `(k+1)/(n+1)` -/
noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eps_eventually (S : Setting Ω)
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (t : ℝ) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, S.ε (kk n (fl n t)) ω = S.ε t.toNNReal ω := by
  obtain ⟨h, hh, hc⟩ := hR ω t.toNNReal
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h from hh)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b1, b2⟩ := kk_fl_bounds n t
  apply hc
  · exact le_of_lt (by exact_mod_cast b1)
  · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (kk n (fl n t) : ℝ) < (t.toNNReal : ℝ) + (h : ℝ) := by linarith
    exact_mod_cast this

lemma epsG_meas (S : Setting Ω) (hA : ∀ t, Measurable[S.ℱ t] (S.ε t))
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω => g (S.ε p.1.toNNReal p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => g (S.ε (kk n (fl n p.1)) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) (fun k => ?_)
      have hk : Measurable (S.ε (kk n k)) := (hA (kk n k)).mono (S.ℱ.le (kk n k)) le_rfl
      exact (measurable_of_countable g).comp hk
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2))
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eps_eventually S hR p.1 p.2] with n hn
  simp [hn]

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x

lemma M_meas (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable (S.M t) := by
  obtain ⟨hP, hcomp, hB, hchain, -, -, -, hito, -, -⟩ := hS
  have := hcomp
  obtain ⟨a, ha, -, -, hJ⟩ := hito.2 t
  have : AEMeasurable (S.M t) P := by
    refine hJ.aemeasurable (fun n => ?_)
    unfold EthierKurtz.itoStepSum
    refine Finset.aemeasurable_fun_sum _ (fun k hk => ?_)
    have hk' : k < 2 ^ n := Finset.mem_range.1 hk
    exact ((ha n k hk').mono (S.ℱ.le _) le_rfl).aemeasurable.mul
      ((hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _))
  exact aemeasurable_iff_measurable.1 this


section Part2
variable (m : Params) (P : Measure Ω) (S : Setting Ω)

/-- bundled regularity facts extracted from `IsSetting` -/
structure Reg : Prop where
  adapt : ∀ t, Measurable[S.ℱ t] (S.ε t)
  rc : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω
  Mmeas : ∀ t, Measurable (S.M t)
  Mcont : ∀ ω, Continuous fun t => S.M t ω

lemma reg_of (hS : IsSetting m P S) : Reg S :=
  ⟨hS.2.2.2.1.1, hS.2.2.2.1.2.1, M_meas m P S hS, hS.2.2.2.2.2.2.2.2.1⟩

variable {S}

lemma epsG_path (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable (fun t : ℝ => g (S.ε t.toNNReal ω)) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma epsG_bdd (g : Fin 2 → ℝ) (j : Fin 2) : |g j| ≤ |g 0| + |g 1| := by
  fin_cases j <;> simp [abs_nonneg]

lemma sigSq_ii (hR : Reg S) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => m.σ (S.ε s.toNNReal ω) ^ 2) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (fun j => m.σ j ^ 2) ω) _
    (fun x => epsG_bdd (fun j => m.σ j ^ 2) _) a b

lemma sigSqInt_cont (hR : Reg S) (ω : Ω) : Continuous fun t : ℝ≥0 => sigSqInt m S t ω := by
  unfold sigSqInt
  exact (intervalIntegral.continuous_primitive (sigSq_ii m hR ω) 0).comp NNReal.continuous_coe

lemma sigSqInt_meas (hR : Reg S) (t : ℝ≥0) : Measurable fun ω => sigSqInt m S t ω := by
  unfold sigSqInt
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ) => m.σ (S.ε s.toNNReal ω) ^ 2) :=
    ((epsG_meas S hR.adapt hR.rc (fun j => m.σ j ^ 2)).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable


end Part2

lemma kk_tendsto (t : ℝ) :
    Tendsto (fun n => kk n (fl n t)) atTop (𝓝[≥] t.toNNReal) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => le_of_lt (by exact_mod_cast (kk_fl_bounds n t).1)⟩
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((t.toNNReal : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => le_of_lt (kk_fl_bounds n t).1) (fun n => (kk_fl_bounds n t).2)

/-- A right-continuous process with measurable sections is jointly measurable. -/
lemma ctrl_meas (K : ℝ≥0 → Ω → ℝ) (hK : ∀ t, Measurable (K t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => K s ω) (Ici t) t) :
    Measurable (fun p : ℝ × Ω => K p.1.toNNReal p.2) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => K (kk n (fl n p.1)) p.2) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => K (kk n q.1) q.2) :=
      measurable_from_prod_countable_right (f := fun q : ℕ × Ω => K (kk n q.1) q.2)
        (fun k => hK (kk n k))
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => K (kk n q.1) q.2)
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hrc p.2 p.1.toNNReal).tendsto.comp (kk_tendsto p.1)

section Main
variable (m : Params) {S : Setting Ω}

lemma Y_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Y m S x t ω := by
  unfold Y
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Y_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Y m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Y m S x t ω)
    (Y_cont m hR x) (fun t => by
      unfold Y
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma Y_pos (x : ℝ) (hx : 0 < x) (t : ℝ≥0) (ω : Ω) : 0 < Y m S x t ω := by
  unfold Y; positivity

lemma X_eq (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    X m S x I t ω = Y m S x t ω * Real.exp (I t ω) := by
  unfold X Y; rw [mul_assoc, ← Real.exp_add]

end Main

/-- the path `t ↦ e^{MFIrrev.Equilibrium.ext K ω t}` -/
noncomputable def F (K : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ → ℝ := fun t => Real.exp (MFIrrev.Equilibrium.ext K ω t)

section Ctrl
variable {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ}

lemma ext_nonneg (hK : IsControl S K) (ω : Ω) (t : ℝ) : 0 ≤ MFIrrev.Equilibrium.ext K ω t := by
  unfold MFIrrev.Equilibrium.ext; split_ifs
  · exact le_rfl
  · exact hK.2.1 _ _

lemma F_mono (hK : IsControl S K) (ω : Ω) : Monotone (F K ω) := by
  intro s t hst
  unfold F MFIrrev.Equilibrium.ext
  apply Real.exp_le_exp.2
  by_cases ht : t < 0
  · have hs : s < 0 := lt_of_le_of_lt hst ht
    simp [hs, ht]
  · by_cases hs : s < 0
    · simp only [hs, ht, if_true, if_false]; exact hK.2.1 _ _
    · simp only [hs, ht, if_false]
      exact hK.2.2.1 ω (Real.toNNReal_le_toNNReal hst)

lemma path_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => K s.toNNReal ω) (Ici t) t := by
  have h := hK.2.2.2 ω t.toNNReal
  exact ContinuousWithinAt.comp (g := fun s => K s ω) (f := Real.toNNReal) h
    continuous_real_toNNReal.continuousWithinAt
    (fun s hs => Real.toNNReal_le_toNNReal hs)

lemma F_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) : ContinuousWithinAt (F K ω) (Ioi t) t := by
  by_cases ht : t < 0
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [F, MFIrrev.Equilibrium.ext, show s < 0 from hs]
  · push Not at ht
    have h1 : ContinuousWithinAt (fun s : ℝ => Real.exp (K s.toNNReal ω)) (Ici t) t :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt (path_rc hK ω t)
    refine (h1.congr (fun s hs => ?_) ?_).mono Ioi_subset_Ici_self
    · have : ¬ s < 0 := not_lt.2 (le_trans ht hs)
      simp [F, MFIrrev.Equilibrium.ext, this]
    · have : ¬ t < 0 := not_lt.2 ht
      simp [F, MFIrrev.Equilibrium.ext, this]

lemma stieltjes_coe (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    (F_mono hK ω).stieltjesFunction t = F K ω t :=
  (F_mono hK ω).continuousWithinAt_Ioi_iff_rightLim_eq.1 (F_rc hK ω t)

lemma expMeasure_eq (hK : IsControl S K) (ω : Ω) :
    MFIrrev.Equilibrium.expMeasure K ω = (F_mono hK ω).stieltjesFunction.measure := by
  unfold MFIrrev.Equilibrium.expMeasure
  exact dif_pos (F_mono hK ω)

lemma F_neg (ω : Ω) {t : ℝ} (ht : t < 0) : F K ω t = 1 := by
  simp [F, MFIrrev.Equilibrium.ext, ht]

lemma expMeasure_Iic (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    MFIrrev.Equilibrium.expMeasure K ω (Iic t) = ENNReal.ofReal (F K ω t - 1) := by
  rw [expMeasure_eq hK ω, StieltjesFunction.measure_Iic _ (l := 1), stieltjes_coe hK ω t]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
  rw [stieltjes_coe hK ω s, F_neg ω hs]

lemma F_meas (hK : IsControl S K) (t : ℝ) : Measurable fun ω => F K ω t := by
  unfold F MFIrrev.Equilibrium.ext
  by_cases ht : t < 0
  · simp only [ht, if_true]; exact measurable_const
  · simp only [ht, if_false]
    exact Real.measurable_exp.comp ((hK.1 _).mono (S.ℱ.le _) le_rfl)

end Ctrl


/-- the mixed control `log((e^I + e^{I'})/2)` -/
noncomputable def mix (I I' : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => Real.log ((Real.exp (I t ω) + Real.exp (I' t ω)) / 2)

lemma exp_mix (I I' : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (mix I I' t ω) = (Real.exp (I t ω) + Real.exp (I' t ω)) / 2 :=
  Real.exp_log (by positivity)

section Mix
variable {S : Setting Ω} {I I' : ℝ≥0 → Ω → ℝ}

lemma F_mix (ω : Ω) (t : ℝ) : F (mix I I') ω t = (F I ω t + F I' ω t) / 2 := by
  unfold F MFIrrev.Equilibrium.ext
  split_ifs
  · norm_num
  · exact exp_mix I I' _ ω

lemma mix_control (hI : IsControl S I) (hI' : IsControl S I') : IsControl S (mix I I') := by
  refine ⟨fun t => ?_, fun t ω => ?_, fun ω => ?_, fun ω t => ?_⟩
  · exact Real.measurable_log.comp (((Real.measurable_exp.comp (hI.1 t)).add
      (Real.measurable_exp.comp (hI'.1 t))).div_const 2)
  · unfold mix
    apply Real.log_nonneg
    have h1 := Real.add_one_le_exp (I t ω)
    have h2 := Real.add_one_le_exp (I' t ω)
    have := hI.2.1 t ω
    have := hI'.2.1 t ω
    linarith
  · intro s t hst
    unfold mix
    apply Real.log_le_log (by positivity)
    have h1 := Real.exp_le_exp.2 (hI.2.2.1 ω hst)
    have h2 := Real.exp_le_exp.2 (hI'.2.2.1 ω hst)
    linarith
  · unfold mix
    refine ContinuousWithinAt.log ?_ (by positivity)
    exact (((Real.continuous_exp.continuousAt.comp_continuousWithinAt (hI.2.2.2 ω t)).add
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt (hI'.2.2.2 ω t))).div_const 2)

lemma expMeasure_mix (hI : IsControl S I) (hI' : IsControl S I') (ω : Ω) :
    MFIrrev.Equilibrium.expMeasure (mix I I') ω
      = (2⁻¹ : ℝ≥0) • (MFIrrev.Equilibrium.expMeasure I ω + MFIrrev.Equilibrium.expMeasure I' ω) := by
  rw [expMeasure_eq (mix_control hI hI') ω, expMeasure_eq hI ω, expMeasure_eq hI' ω,
    ← StieltjesFunction.measure_add, ← StieltjesFunction.measure_smul]
  congr 1
  refine StieltjesFunction.ext fun t => ?_
  rw [stieltjes_coe (mix_control hI hI') ω t, F_mix]
  change _ = ((2⁻¹ : ℝ≥0) : ℝ) * ((F_mono hI ω).stieltjesFunction t
    + (F_mono hI' ω).stieltjesFunction t)
  rw [stieltjes_coe hI ω t, stieltjes_coe hI' ω t]
  push_cast
  ring

lemma circInt_mix (m : Params) (x : ℝ) (r : ℝ) (hI : IsControl S I) (hI' : IsControl S I')
    (ω : Ω) :
    circInt m S x (mix I I') r ω = 2⁻¹ * (circInt m S x I r ω + circInt m S x I' r ω) := by
  unfold circInt
  rw [expMeasure_mix hI hI' ω, Measure.restrict_smul, lintegral_smul_measure,
    Measure.restrict_add, lintegral_add_measure]
  rw [ENNReal.smul_def]
  simp

end Mix

/-- measurability of `ω ↦ ∫⁻ G(ω,·) dν_ω` for a measurable family of finite measures -/
lemma family_lintegral_meas {ν : Ω → Measure ℝ} (hν : Measurable ν)
    (hfin : ∀ ω, IsFiniteMeasure (ν ω)) {G : Ω × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun ω => ∫⁻ t, G (ω, t) ∂(ν ω) := by
  set c : Ω → ℝ≥0∞ := fun ω => ν ω univ with hc_def
  have hc : Measurable c := (Measure.measurable_coe MeasurableSet.univ).comp hν
  have hν' : Measurable (fun ω => (c ω)⁻¹ • ν ω) :=
    Measure.measurable_of_measurable_coe _ (fun s hs => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact hc.inv.mul ((Measure.measurable_coe hs).comp hν))
  let κ : Kernel Ω ℝ := ⟨fun ω => (c ω)⁻¹ • ν ω, hν'⟩
  haveI : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun ω => ?_⟩⟩
    change ((c ω)⁻¹ • ν ω) univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  have key : ∀ ω, ∫⁻ t, G (ω, t) ∂(ν ω) = c ω * ∫⁻ t, G (ω, t) ∂(κ ω) := by
    intro ω
    change _ = c ω * ∫⁻ t, G (ω, t) ∂((c ω)⁻¹ • ν ω)
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
    by_cases h0 : c ω = 0
    · have : ν ω = 0 := Measure.measure_univ_eq_zero.1 h0
      simp [this]
    · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  simp_rw [key]
  exact hc.mul (Measurable.lintegral_kernel_prod_right' (κ := κ) hG)

section CircMeas
variable (m : Params) {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ}

lemma restrict_meas (hK : IsControl S K) (n : ℝ) :
    Measurable fun ω => (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic n) := by
  haveI : ∀ ω, IsFiniteMeasure ((MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic n)) :=
    fun ω => ⟨by rw [Measure.restrict_apply_univ, expMeasure_Iic hK]; exact ENNReal.ofReal_lt_top⟩
  refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨t, rfl⟩
    simp_rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, expMeasure_Iic hK]
    exact ENNReal.measurable_ofReal.comp ((F_meas hK _).sub measurable_const)
  · simp_rw [Measure.restrict_apply_univ, expMeasure_Iic hK]
    exact ENNReal.measurable_ofReal.comp ((F_meas hK _).sub measurable_const)

lemma circInt_meas (hR : Reg S) (hK : IsControl S K) (x r : ℝ) :
    Measurable fun ω => circInt m S x K r ω := by
  set g : Ω × ℝ → ℝ≥0∞ := fun p =>
    (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-r * t) * Y m S x t.toNNReal p.1)) p.2
    with hg
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ (measurableSet_Ici.preimage measurable_snd)
    refine ENNReal.measurable_ofReal.comp ?_
    refine (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul ?_
    exact (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have key : ∀ ω, circInt m S x K r ω
      = ⨆ n : ℕ, ∫⁻ t, g (ω, t) ∂((MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic (n : ℝ))) := by
    intro ω
    unfold circInt
    rw [← lintegral_indicator measurableSet_Ici]
    have hgω : Measurable fun t => g (ω, t) := hgm.comp (measurable_const.prodMk measurable_id)
    simp_rw [← lintegral_indicator measurableSet_Iic]
    rw [← lintegral_iSup (fun n => hgω.indicator measurableSet_Iic)]
    · congr 1
      funext t
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_ge t
        refine le_iSup_of_le n ?_
        rw [indicator_of_mem (show t ∈ Iic (n : ℝ) from hn)]
      · exact iSup_le fun n => indicator_le_self _ _ _
    · intro a b hab
      exact indicator_le_indicator_of_subset (Iic_subset_Iic.2 (by exact_mod_cast hab))
        (fun _ => zero_le)
  simp_rw [key]
  refine Measurable.iSup fun n => ?_
  exact family_lintegral_meas (restrict_meas hK n) (fun ω => ⟨by
    rw [Measure.restrict_apply_univ, expMeasure_Iic hK]; exact ENNReal.ofReal_lt_top⟩) hgm

end CircMeas


lemma ofReal_avg_le {w u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : w ≤ (u + v) / 2) :
    ENNReal.ofReal w ≤ 2⁻¹ * (ENNReal.ofReal u + ENNReal.ofReal v) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
  rw [← ENNReal.ofReal_add hu hv, h2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

section Final
variable (m : Params) (S : Setting Ω)

/-- the integrand of `J` on `Ω × ℝ` -/
noncomputable def fK (x : ℝ) (Q : Fin 2 → ℝ) (K : ℝ≥0 → Ω → ℝ) (p : Ω × ℝ) : ℝ :=
  Real.exp (-m.ρ * p.2) * (eta m Q (S.ε p.2.toNNReal p.1) * X m S x K p.2.toNNReal p.1
    - m.c * X m S x K p.2.toNNReal p.1 ^ 2)

/-- the concavity defect `e^{−ρt} Y_t² (e^{I_t} − e^{I'_t})²` -/
noncomputable def dfun (x : ℝ) (I I' : ℝ≥0 → Ω → ℝ) (p : Ω × ℝ) : ℝ :=
  Real.exp (-m.ρ * p.2) * (Y m S x p.2.toNNReal p.1 ^ 2 *
    (Real.exp (I p.2.toNNReal p.1) - Real.exp (I' p.2.toNNReal p.1)) ^ 2)

lemma J_eq_def (P : Measure Ω) (x : ℝ) (i : Fin 2) (Q : Fin 2 → ℝ) (K : ℝ≥0 → Ω → ℝ) :
    J m P S x i Q K = ∫ ω, (∫ t, fK m S x Q K (ω, t) ∂(volume.restrict (Ici (0 : ℝ)))
      - m.κ * (circInt m S x K m.ρ ω).toReal) ∂(Pcond P S i) := rfl

lemma fK_mix (x : ℝ) (Q : Fin 2 → ℝ) (I I' : ℝ≥0 → Ω → ℝ) (p : Ω × ℝ) :
    fK m S x Q (mix I I') p = 2⁻¹ * (fK m S x Q I p + fK m S x Q I' p)
      + m.c / 4 * dfun m S x I I' p := by
  unfold fK dfun
  rw [X_eq, X_eq, X_eq, exp_mix]
  ring

lemma X_mix (x : ℝ) (I I' : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    X m S x (mix I I') t ω = (X m S x I t ω + X m S x I' t ω) / 2 := by
  rw [X_eq, X_eq, X_eq, exp_mix]; ring

end Final

theorem main (m : Params) (hρ : 0 < m.ρ) (hc : 0 < m.c)
    (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (Q : Fin 2 → ℝ) (I I' : ℝ≥0 → Ω → ℝ)
    (hI : IsAdmissible m P S x i I) (hI' : IsAdmissible m P S x i I')
    (hopt : ∀ I'', IsAdmissible m P S x i I'' → J m P S x i Q I'' ≤ J m P S x i Q I)
    (hopt' : ∀ I'', IsAdmissible m P S x i I'' → J m P S x i Q I'' ≤ J m P S x i Q I') :
    ∀ᵐ ω ∂(Pcond P S i), ∀ t, I t ω = I' t ω := by
  have hR : Reg S := reg_of m P S hS
  haveI : IsProbabilityMeasure P := hS.1
  haveI hPc : IsProbabilityMeasure (Pcond P S i) := cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'
  set Pc := Pcond P S i with hPc_def
  set ν : Measure ℝ := volume.restrict (Ici (0 : ℝ)) with hν_def
  -- joint measurability
  have hYm : Measurable (fun p : Ω × ℝ => Y m S x p.2.toNNReal p.1) :=
    (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hKm : ∀ K, IsControl S K → Measurable (fun p : Ω × ℝ => K p.2.toNNReal p.1) := fun K hK =>
    (ctrl_meas K (fun t => (hK.1 t).mono (S.ℱ.le t) le_rfl) hK.2.2.2).comp measurable_swap
  have hXm : ∀ K, IsControl S K → Measurable (fun p : Ω × ℝ => X m S x K p.2.toNNReal p.1) := by
    intro K hK
    simp_rw [X_eq]
    exact hYm.mul (Real.measurable_exp.comp (hKm K hK))
  have hXT : ∀ K, IsControl S K → ∀ T : ℝ≥0, Measurable (fun ω => X m S x K T ω) := by
    intro K hK T
    simp_rw [X_eq]
    exact ((Y_meas m hR x).comp (measurable_const.prodMk measurable_id)).mul
      (Real.measurable_exp.comp ((hK.1 T).mono (S.ℱ.le T) le_rfl))
  have hεm : Measurable (fun p : Ω × ℝ => eta m Q (S.ε p.2.toNNReal p.1)) :=
    (epsG_meas S hR.adapt hR.rc (eta m Q)).comp measurable_swap
  have hem : Measurable (fun p : Ω × ℝ => Real.exp (-m.ρ * p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  -- the quadratic energy `L`
  have hL2m : ∀ K, IsControl S K → Measurable (fun p : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (-m.ρ * p.2) * X m S x K p.2.toNNReal p.1 ^ 2)) := fun K hK =>
    ENNReal.measurable_ofReal.comp (hem.mul ((hXm K hK).pow_const 2))
  have hLm : ∀ K, IsControl S K → Measurable (fun ω => ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x K t.toNNReal ω ^ 2)) := fun K hK =>
    (hL2m K hK).lintegral_prod_right'
  have hLfin : ∀ K, IsAdmissible m P S x i K → ∫⁻ ω, (∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x K t.toNNReal ω ^ 2)) ∂Pc < ⊤ :=
    fun K hK => lt_of_le_of_lt (lintegral_mono fun ω => le_self_add) hK.2.2
  have hCfin : ∀ K, IsAdmissible m P S x i K → ∫⁻ ω, circInt m S x K m.ρ ω ∂Pc < ⊤ :=
    fun K hK => lt_of_le_of_lt (lintegral_mono fun ω => le_add_self) hK.2.2
  have hCm : ∀ K, IsControl S K → Measurable (fun ω => circInt m S x K m.ρ ω) :=
    fun K hK => circInt_meas m hR hK x m.ρ
  have hCint : ∀ K, IsAdmissible m P S x i K →
      Integrable (fun ω => (circInt m S x K m.ρ ω).toReal) Pc := fun K hK =>
    integrable_toReal_of_lintegral_ne_top (hCm K hK.1).aemeasurable (hCfin K hK).ne
  -- the mixed control is admissible
  have hmixC := mix_control hI.1 hI'.1
  have hLmix : ∀ ω, (∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x (mix I I') t.toNNReal ω ^ 2))
      ≤ 2⁻¹ * ((∫⁻ t in Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2))
        + ∫⁻ t in Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I' t.toNNReal ω ^ 2)) := by
    intro ω
    have hm1 : Measurable (fun t : ℝ =>
        ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) :=
      (hL2m I hI.1).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun t => ?_
    refine ofReal_avg_le (by positivity) (by positivity) ?_
    rw [X_mix]
    have he := (Real.exp_pos (-m.ρ * t)).le
    nlinarith [sq_nonneg (X m S x I t.toNNReal ω - X m S x I' t.toNNReal ω),
      mul_nonneg he (sq_nonneg (X m S x I t.toNNReal ω - X m S x I' t.toNNReal ω))]
  have hmix : IsAdmissible m P S x i (mix I I') := by
    refine ⟨hmixC, ?_, ?_⟩
    · have hup := ENNReal.Tendsto.const_mul (hI.2.1.add hI'.2.1)
        (Or.inr (show (2⁻¹ : ℝ≥0∞) ≠ ⊤ by simp))
      rw [add_zero, mul_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun T => zero_le) (fun T => ?_)
      simp only [Pi.add_apply]
      have hm1 : Measurable (fun ω =>
          ENNReal.ofReal (Real.exp (-m.ρ * T) * X m S x I T ω ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul ((hXT I hI.1 T).pow_const 2))
      rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun ω => ofReal_avg_le (by positivity) (by positivity) ?_
      rw [X_mix]
      have he := (Real.exp_pos (-m.ρ * T)).le
      nlinarith [mul_nonneg he (sq_nonneg (X m S x I T ω - X m S x I' T ω))]
    · calc ∫⁻ ω, ((∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)
              * X m S x (mix I I') t.toNNReal ω ^ 2)) + circInt m S x (mix I I') m.ρ ω) ∂Pc
          ≤ ∫⁻ ω, 2⁻¹ * (((∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)
              * X m S x I t.toNNReal ω ^ 2)) + circInt m S x I m.ρ ω)
            + ((∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)
              * X m S x I' t.toNNReal ω ^ 2)) + circInt m S x I' m.ρ ω)) ∂Pc := by
            refine lintegral_mono fun ω => ?_
            rw [circInt_mix m x m.ρ hI.1 hI'.1 ω]
            calc _ ≤ 2⁻¹ * ((∫⁻ t in Ici (0 : ℝ),
                      ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2))
                    + ∫⁻ t in Ici (0 : ℝ),
                      ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I' t.toNNReal ω ^ 2))
                  + 2⁻¹ * (circInt m S x I m.ρ ω + circInt m S x I' m.ρ ω) :=
                  add_le_add_left (hLmix ω) _
              _ = _ := by ring
        _ = 2⁻¹ * (∫⁻ ω, ((∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)
              * X m S x I t.toNNReal ω ^ 2)) + circInt m S x I m.ρ ω) ∂Pc
            + ∫⁻ ω, ((∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)
              * X m S x I' t.toNNReal ω ^ 2)) + circInt m S x I' m.ρ ω) ∂Pc) := by
            have hm1 : Measurable (fun ω => (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
                (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) + circInt m S x I m.ρ ω) :=
              (hLm I hI.1).add (hCm I hI.1)
            rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm1]
        _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hI.2.2, hI'.2.2⟩)
  -- integrability of the running payoff on `Ω × [0,∞)`
  set H : ℝ := |eta m Q 0| + |eta m Q 1| with hH
  have hH0 : 0 ≤ H := by positivity
  have hE : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)) < ⊤ :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2
      (integrableOn_exp_mul_Ioi (by linarith : -m.ρ < 0) 0)).lintegral_lt_top
  have hfKm : ∀ K, IsControl S K → Measurable (fK m S x Q K) := by
    intro K hK
    unfold fK
    exact hem.mul ((hεm.mul (hXm K hK)).sub (measurable_const.mul ((hXm K hK).pow_const 2)))
  have hXpos : ∀ K t ω, 0 < X m S x K t ω := by
    intro K t ω; unfold X; positivity
  have hfint : ∀ K, IsAdmissible m P S x i K → Integrable (fK m S x Q K) (Pc.prod ν) := by
    intro K hK
    refine ⟨(hfKm K hK.1).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ (hfKm K hK.1).enorm.aemeasurable]
    have hpt : ∀ ω t, ‖fK m S x Q K (ω, t)‖ₑ ≤ ENNReal.ofReal H * ENNReal.ofReal (Real.exp (-m.ρ * t))
        + ENNReal.ofReal (H + m.c) *
          ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x K t.toNNReal ω ^ 2) := by
      intro ω t
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hH0, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (mul_nonneg hH0 (Real.exp_pos _).le)
          (mul_nonneg (by linarith) (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold fK
      set e := Real.exp (-m.ρ * t)
      set Xv := X m S x K t.toNNReal ω
      have he : 0 < e := Real.exp_pos _
      have hXv : 0 < Xv := hXpos _ _ _
      have hη : |eta m Q (S.ε t.toNNReal ω)| ≤ H := epsG_bdd (eta m Q) _
      rw [abs_mul, abs_of_pos he]
      have h1 : |eta m Q (S.ε t.toNNReal ω) * Xv - m.c * Xv ^ 2| ≤ H * Xv + m.c * Xv ^ 2 := by
        calc _ ≤ |eta m Q (S.ε t.toNNReal ω) * Xv| + |m.c * Xv ^ 2| := abs_sub _ _
          _ = |eta m Q (S.ε t.toNNReal ω)| * Xv + m.c * Xv ^ 2 := by
              rw [abs_mul, abs_of_pos hXv, abs_of_pos (mul_pos hc (pow_pos hXv 2))]
          _ ≤ H * Xv + m.c * Xv ^ 2 := by gcongr
      have h2 : Xv ≤ 1 + Xv ^ 2 := by nlinarith [sq_nonneg (Xv - 1)]
      have h3 : H * Xv ≤ H * (1 + Xv ^ 2) := mul_le_mul_of_nonneg_left h2 hH0
      calc e * |eta m Q (S.ε t.toNNReal ω) * Xv - m.c * Xv ^ 2| ≤ e * (H * Xv + m.c * Xv ^ 2) :=
            mul_le_mul_of_nonneg_left h1 he.le
        _ ≤ e * (H * (1 + Xv ^ 2) + m.c * Xv ^ 2) := by gcongr
        _ = H * e + (H + m.c) * (e * Xv ^ 2) := by ring
    calc ∫⁻ ω, ∫⁻ t, ‖fK m S x Q K (ω, t)‖ₑ ∂ν ∂Pc
        ≤ ∫⁻ ω, (ENNReal.ofReal H * (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)))
            + ENNReal.ofReal (H + m.c) * ∫⁻ t in Ici (0 : ℝ),
              ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x K t.toNNReal ω ^ 2)) ∂Pc := by
          refine lintegral_mono fun ω => ?_
          have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal H * ENNReal.ofReal (Real.exp (-m.ρ * t))) :=
            measurable_const.mul (ENNReal.measurable_ofReal.comp
              (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
          have hm2 : Measurable (fun t : ℝ =>
              ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x K t.toNNReal ω ^ 2)) :=
            (hL2m K hK.1).comp (measurable_const.prodMk measurable_id)
          calc ∫⁻ t, ‖fK m S x Q K (ω, t)‖ₑ ∂ν
              ≤ ∫⁻ t, (ENNReal.ofReal H * ENNReal.ofReal (Real.exp (-m.ρ * t))
                + ENNReal.ofReal (H + m.c) *
                  ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x K t.toNNReal ω ^ 2)) ∂ν :=
                lintegral_mono fun t => hpt ω t
            _ = _ := by
                have hm3 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-m.ρ * t))) :=
                  ENNReal.measurable_ofReal.comp
                    (Real.measurable_exp.comp (measurable_const.mul measurable_id))
                rw [lintegral_add_left hm1, lintegral_const_mul _ hm3, lintegral_const_mul _ hm2]
      _ < ⊤ := by
          have hm0 : Measurable (fun _ : Ω => ENNReal.ofReal H *
              ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t))) := measurable_const
          rw [lintegral_add_left hm0, lintegral_const, lintegral_const_mul _ (hLm K hK.1)]
          refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
          · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE) (by simp)
          · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hLfin K hK)
  -- integrability of the concavity defect
  have hdm : Measurable (dfun m S x I I') := by
    unfold dfun
    exact hem.mul ((hYm.pow_const 2).mul (((Real.measurable_exp.comp (hKm I hI.1)).sub
      (Real.measurable_exp.comp (hKm I' hI'.1))).pow_const 2))
  have hdnn : ∀ p, 0 ≤ dfun m S x I I' p := fun p => by unfold dfun; positivity
  have hdint : Integrable (dfun m S x I I') (Pc.prod ν) := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hdm.enorm.aemeasurable]
    have hpt : ∀ ω t, ‖dfun m S x I I' (ω, t)‖ₑ ≤ 2 * ENNReal.ofReal (Real.exp (-m.ρ * t)
          * X m S x I t.toNNReal ω ^ 2) + 2 * ENNReal.ofReal (Real.exp (-m.ρ * t)
          * X m S x I' t.toNNReal ω ^ 2) := by
      intro ω t
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hdnn _)]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold dfun
      rw [X_eq, X_eq]
      have he := (Real.exp_pos (-m.ρ * t)).le
      set a := Real.exp (I t.toNNReal ω)
      set b := Real.exp (I' t.toNNReal ω)
      set y := Y m S x t.toNNReal ω
      have : y ^ 2 * (a - b) ^ 2 ≤ 2 * (y * a) ^ 2 + 2 * (y * b) ^ 2 := by
        nlinarith [sq_nonneg (y * a + y * b)]
      nlinarith [mul_le_mul_of_nonneg_left this he]
    calc ∫⁻ ω, ∫⁻ t, ‖dfun m S x I I' (ω, t)‖ₑ ∂ν ∂Pc
        ≤ ∫⁻ ω, (2 * (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t)
            * X m S x I t.toNNReal ω ^ 2)) + 2 * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
              (Real.exp (-m.ρ * t) * X m S x I' t.toNNReal ω ^ 2)) ∂Pc := by
          refine lintegral_mono fun ω => ?_
          have hm1 : Measurable (fun t : ℝ =>
              2 * ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) :=
            ((hL2m I hI.1).comp (measurable_const.prodMk measurable_id)).const_mul _
          calc ∫⁻ t, ‖dfun m S x I I' (ω, t)‖ₑ ∂ν ≤ ∫⁻ t, (2 * ENNReal.ofReal (Real.exp (-m.ρ * t)
                * X m S x I t.toNNReal ω ^ 2) + 2 * ENNReal.ofReal (Real.exp (-m.ρ * t)
                * X m S x I' t.toNNReal ω ^ 2)) ∂ν := lintegral_mono fun t => hpt ω t
            _ = _ := by
                have hm2 : Measurable (fun t : ℝ =>
                    ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) :=
                  (hL2m I hI.1).comp (measurable_const.prodMk measurable_id)
                have hm3 : Measurable (fun t : ℝ =>
                    ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I' t.toNNReal ω ^ 2)) :=
                  (hL2m I' hI'.1).comp (measurable_const.prodMk measurable_id)
                rw [lintegral_add_left hm1, lintegral_const_mul _ hm2, lintegral_const_mul _ hm3]
      _ < ⊤ := by
          have hm0 : Measurable (fun ω => 2 * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
              (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) := (hLm I hI.1).const_mul _
          rw [lintegral_add_left hm0, lintegral_const_mul _ (hLm I hI.1),
            lintegral_const_mul _ (hLm I' hI'.1)]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (hLfin I hI),
            ENNReal.mul_lt_top (by simp) (hLfin I' hI')⟩
  -- `J` as a product integral
  have hJ : ∀ K, IsAdmissible m P S x i K → J m P S x i Q K
      = ∫ p, fK m S x Q K p ∂(Pc.prod ν) - m.κ * ∫ ω, (circInt m S x K m.ρ ω).toReal ∂Pc := by
    intro K hK
    rw [J_eq_def]
    show ∫ ω, (∫ t, fK m S x Q K (ω, t) ∂ν - m.κ * (circInt m S x K m.ρ ω).toReal) ∂Pc = _
    rw [integral_sub (hfint K hK).integral_prod_left ((hCint K hK).const_mul m.κ),
      integral_const_mul, integral_prod _ (hfint K hK)]
  have hCmix_ae : ∀ᵐ ω ∂Pc, (circInt m S x (mix I I') m.ρ ω).toReal
      = 2⁻¹ * ((circInt m S x I m.ρ ω).toReal + (circInt m S x I' m.ρ ω).toReal) := by
    filter_upwards [ae_lt_top (hCm I hI.1) (hCfin I hI).ne,
      ae_lt_top (hCm I' hI'.1) (hCfin I' hI').ne] with ω h1 h2
    rw [circInt_mix m x m.ρ hI.1 hI'.1 ω, ENNReal.toReal_mul, ENNReal.toReal_add h1.ne h2.ne]
    simp
  have hmixJ : J m P S x i Q (mix I I') = 2⁻¹ * (J m P S x i Q I + J m P S x i Q I')
      + m.c / 4 * ∫ p, dfun m S x I I' p ∂(Pc.prod ν) := by
    rw [hJ _ hmix, hJ I hI, hJ I' hI']
    have e1 : ∫ p, fK m S x Q (mix I I') p ∂(Pc.prod ν)
        = 2⁻¹ * (∫ p, fK m S x Q I p ∂(Pc.prod ν) + ∫ p, fK m S x Q I' p ∂(Pc.prod ν))
          + m.c / 4 * ∫ p, dfun m S x I I' p ∂(Pc.prod ν) := by
      simp_rw [fK_mix]
      have i1 : Integrable (fun p => 2⁻¹ * (fK m S x Q I p + fK m S x Q I' p)) (Pc.prod ν) :=
        ((hfint I hI).add (hfint I' hI')).const_mul _
      have i2 : Integrable (fun p => m.c / 4 * dfun m S x I I' p) (Pc.prod ν) :=
        hdint.const_mul _
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
        integral_add (hfint I hI) (hfint I' hI')]
    have e2 : ∫ ω, (circInt m S x (mix I I') m.ρ ω).toReal ∂Pc
        = 2⁻¹ * (∫ ω, (circInt m S x I m.ρ ω).toReal ∂Pc
          + ∫ ω, (circInt m S x I' m.ρ ω).toReal ∂Pc) := by
      rw [integral_congr_ae hCmix_ae, integral_const_mul, integral_add (hCint I hI) (hCint I' hI')]
    rw [e1, e2]; ring
  -- optimality of both controls forces the defect to vanish
  have hJeq : J m P S x i Q I = J m P S x i Q I' := le_antisymm (hopt' I hI) (hopt I' hI')
  have hle := hopt _ hmix
  have hd0 : ∫ p, dfun m S x I I' p ∂(Pc.prod ν) = 0 := by
    have hnn : 0 ≤ ∫ p, dfun m S x I I' p ∂(Pc.prod ν) := integral_nonneg hdnn
    rw [hmixJ, ← hJeq] at hle
    have hc4 : 0 < m.c / 4 := by linarith
    by_contra h
    have hpos : 0 < ∫ p, dfun m S x I I' p ∂(Pc.prod ν) := lt_of_le_of_ne hnn (Ne.symm h)
    have := mul_pos hc4 hpos
    linarith
  have hae : dfun m S x I I' =ᵐ[Pc.prod ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => hdnn p) hdint).1 hd0
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with ω hω
  intro t0
  by_contra hne
  have hexp_ne : Real.exp (I t0 ω) ≠ Real.exp (I' t0 ω) := fun h => hne (Real.exp_injective h)
  set g : ℝ → ℝ := fun s => Real.exp (I s.toNNReal ω) - Real.exp (I' s.toNNReal ω) with hg
  have hg0 : g t0 ≠ 0 := by
    simp only [hg, Real.toNNReal_coe]; exact sub_ne_zero.2 hexp_ne
  have hgc : ContinuousWithinAt g (Ici (t0 : ℝ)) t0 :=
    (Real.continuous_exp.continuousAt.comp_continuousWithinAt (path_rc hI.1 ω t0)).sub
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt (path_rc hI'.1 ω t0))
  have hev : ∀ᶠ s in 𝓝[≥] (t0 : ℝ), g s ≠ 0 := hgc.eventually_ne hg0
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hpos : Ico (t0 : ℝ) u ⊆ {s | dfun m S x I I' (ω, s) ≠ 0} := by
    intro s hs
    have hgs : g s ≠ 0 := hsub hs
    have hY := Y_pos m (S := S) x hx s.toNNReal ω
    simp only [mem_setOf_eq]
    unfold dfun
    exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (pow_ne_zero 2 hY.ne') (pow_ne_zero 2 hgs))
  have hnull : ν {s | dfun m S x I I' (ω, s) ≠ 0} = 0 := by
    rw [ae_iff] at hω; simpa using hω
  have hIco : ν (Ico (t0 : ℝ) u) = 0 := measure_mono_null hpos hnull
  have hsI : Ico (t0 : ℝ) u ∩ Ici 0 = Ico (t0 : ℝ) u :=
    inter_eq_left.2 (fun s hs => mem_Ici.2 (le_trans t0.2 hs.1))
  rw [hν_def, Measure.restrict_apply measurableSet_Ico, hsI, Real.volume_Ico,
    ENNReal.ofReal_eq_zero] at hIco
  have hu' : (t0 : ℝ) < u := hu
  linarith

end MFIrrevOCU

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hρ : 0 < m.ρ) (hc : 0 < m.c)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (Q : Fin 2 → ℝ) (I I' : ℝ≥0 → Ω → ℝ)
    (hI : IsAdmissible m P S x i I) (hI' : IsAdmissible m P S x i I')
    (hopt : ∀ I'', IsAdmissible m P S x i I'' → J m P S x i Q I'' ≤ J m P S x i Q I)
    (hopt' : ∀ I'', IsAdmissible m P S x i I'' → J m P S x i Q I'' ≤ J m P S x i Q I') :
    ∀ᵐ ω ∂(Pcond P S i), ∀ t, I t ω = I' t ω :=
  MFIrrevOCU.main m hρ hc P S hS x hx i Q I I' hI hI' hopt hopt'
