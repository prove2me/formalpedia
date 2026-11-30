-- Prove2me | solution 1 for BauerleRiederMDP.LPDuality.occupationMeasure_mem_ZD
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:33:52.082175+00:00
-- url     : https://prove2.me/submissions/7729bc88-fa89-4173-b772-caef28c39609

import Mathlib
import Definitions.hex_c2.hex_e6.Def_MDPFinance_LPDuality_Model
import Definitions.hex_ba.hex_46.Def_MDPFinance_LPDuality_Bounding
import Definitions.hex_a2.hex_73.Def_MDPFinance_LPDuality_Value
import Definitions.hex_e0.hex_46.Def_MDPFinance_LPDuality_LP
import Definitions.hex_60.hex_4b.Def_BauerleRiederMDP_LPDuality_stateLaw
import Definitions.hex_e5.hex_e8.Def_BauerleRiederMDP_LPDuality_occupationMeasure

open MeasureTheory ProbabilityTheory MDPFinance.LPDuality

open BauerleRiederMDP.LPDuality

namespace OccZDAux

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

theorem ae_mem_D (M : MarkovDecisionModel E A) (b : E → ℝ) (hb1 : ∀ x, 1 ≤ b x)
    (μ : Measure (E × A)) (hμ : μ ∈ Mb M b) : ∀ᵐ xa ∂μ, xa ∈ M.D := by
  have hfin : μ Set.univ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hμ.2.ne ?_
    calc μ Set.univ = ∫⁻ _, 1 ∂μ := by simp
      _ ≤ ∫⁻ xa, ENNReal.ofReal (b xa.1) ∂μ := by
        apply lintegral_mono; intro xa
        simpa using ENNReal.ofReal_le_ofReal (hb1 xa.1)
  rw [ae_iff]
  have : {a | ¬ a ∈ M.D} = M.Dᶜ := rfl
  rw [this, measure_compl M.hD_meas (ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ _))),
    hμ.1, tsub_self]

theorem integrable_of_bound (M : MarkovDecisionModel E A) (b : E → ℝ) (hbm : Measurable b)
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, 1 ≤ b x)
    (μ : Measure (E × A)) (hμ : μ ∈ Mb M b) (f : E × A → ℝ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ xa ∈ M.D, |f xa| ≤ C * b xa.1) : Integrable f μ := by
  have hbI : Integrable (fun xa : E × A => b xa.1) μ :=
    ⟨(hbm.comp measurable_fst).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hb0 _)).2 hμ.2⟩
  refine (hbI.const_mul C).mono' hf ?_
  filter_upwards [ae_mem_D M b hb1 μ hμ] with xa hxa
  simpa [Real.norm_eq_abs] using hC xa hxa

theorem int_bound (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    |∫ x', v x' ∂(M.Q xa)| ≤ c * (αb * b xa.1) := by
  have := M.isMarkovQ
  have hlt : ∫⁻ x', ENNReal.ofReal (b x') ∂(M.Q xa) < ⊤ :=
    lt_of_le_of_lt (hb.hQ xa hxa) ENNReal.ofReal_lt_top
  have hbI : Integrable b (M.Q xa) :=
    ⟨hb.hb_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hb.hb_nonneg _)).2 hlt⟩
  have h1 : ‖∫ x', v x' ∂(M.Q xa)‖ ≤ ∫ x', c * b x' ∂(M.Q xa) :=
    norm_integral_le_of_norm_le (hbI.const_mul c) (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hv x)
  have h2 : ∫ x', b x' ∂(M.Q xa) ≤ αb * b xa.1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb.hb_nonneg)
      hb.hb_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hb.hαb (hb.hb_nonneg _)) (hb.hQ xa hxa)
  rw [integral_const_mul] at h1
  rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

/-- integrability of `xa ↦ v xa.1 - β ∫ v dQ(xa)` and of `r`. -/
theorem integrable_gv (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x)
    (μ : Measure (E × A)) (hμ : μ ∈ Mb M b) (v : E → ℝ) (hv : v ∈ IBb b) :
    Integrable (fun xa : E × A => v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)) μ := by
  obtain ⟨hvm, c, hc, hvc⟩ := hv
  refine integrable_of_bound M b hb.hb_meas hb.hb_nonneg hb1 μ hμ _ ?_ (c + M.β * (c * αb)) ?_
  · refine ((hvm.comp measurable_fst).stronglyMeasurable.sub
      (stronglyMeasurable_const.mul ?_)).aestronglyMeasurable
    exact hvm.stronglyMeasurable.integral_kernel
  · intro xa hxa
    have h1 := int_bound M b cr αb hb v c hc hvc xa hxa
    have h2 := hvc xa.1
    have hβ := M.hβ0
    calc |v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)|
        ≤ |v xa.1| + |M.β * ∫ x', v x' ∂(M.Q xa)| := abs_sub _ _
      _ = |v xa.1| + M.β * |∫ x', v x' ∂(M.Q xa)| := by rw [abs_mul, abs_of_pos hβ]
      _ ≤ c * b xa.1 + M.β * (c * (αb * b xa.1)) := by gcongr
      _ = (c + M.β * (c * αb)) * b xa.1 := by ring

theorem integrable_r (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x)
    (μ : Measure (E × A)) (hμ : μ ∈ Mb M b) : Integrable M.r μ :=
  integrable_of_bound M b hb.hb_meas hb.hb_nonneg hb1 μ hμ _
    M.hr_meas.aestronglyMeasurable cr hb.hr


theorem meas_graph (M : MarkovDecisionModel E A) (π : ℕ → E → A) (hπ : IsPolicyOf M π) (k : ℕ) :
    Measurable (fun x : E => (x, π k x)) := measurable_id.prodMk (hπ k).1

theorem lint_bind_le' (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (f : E → A) (hf : Measurable f)
    (hfD : ∀ x, (x, f x) ∈ M.D) (q : Measure E) :
    ∫⁻ x, ENNReal.ofReal (b x) ∂(q.bind (fun x => M.Q (x, f x))) ≤
      ENNReal.ofReal αb * ∫⁻ x, ENNReal.ofReal (b x) ∂q := by
  have hK : (fun x => M.Q (x, f x)) = ⇑(M.Q.comap (fun x => (x, f x)) (measurable_id.prodMk hf)) := by
    funext x; rw [Kernel.comap_apply]
  rw [hK, Measure.lintegral_bind (Kernel.aemeasurable _) (hb.hb_meas.ennreal_ofReal).aemeasurable,
    ← lintegral_const_mul _ (hb.hb_meas.ennreal_ofReal)]
  apply lintegral_mono
  intro x
  simp only [Kernel.comap_apply]
  rw [← ENNReal.ofReal_mul hb.hαb]
  exact hb.hQ _ (hfD x)

theorem lint_sl_le (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (π : ℕ → E → A) (hπ : IsPolicyOf M π)
    (p : Measure E) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k) ≤
      ENNReal.ofReal αb ^ k * ∫⁻ x, ENNReal.ofReal (b x) ∂p := by
  induction k with
  | zero => simp [stateLaw]
  | succ k ih =>
    show ∫⁻ x, ENNReal.ofReal (b x) ∂((stateLaw M π p k).bind fun x => M.Q (x, π k x)) ≤ _
    refine (lint_bind_le' M b cr αb hb (π k) (hπ k).1 (hπ k).2 _).trans ?_
    rw [pow_succ', mul_assoc]
    gcongr

theorem occ_compl (M : MarkovDecisionModel E A) (π : ℕ → E → A) (hπ : IsPolicyOf M π)
    (p : Measure E) : occupationMeasure M π p M.Dᶜ = 0 := by
  unfold occupationMeasure
  rw [Measure.sum_apply _ M.hD_meas.compl]
  apply ENNReal.tsum_eq_zero.2
  intro k
  rw [Measure.smul_apply, Measure.map_apply (meas_graph M π hπ k) M.hD_meas.compl]
  have : (fun x : E => (x, π k x)) ⁻¹' M.Dᶜ = ∅ := by
    ext x; simp [(hπ k).2 x]
  simp [this]

theorem occ_lint_b (M : MarkovDecisionModel E A) (b : E → ℝ) (hbm : Measurable b)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (p : Measure E) :
    ∫⁻ xa, ENNReal.ofReal (b xa.1) ∂(occupationMeasure M π p) =
      ∑' k, ENNReal.ofReal (M.β ^ k) * ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k) := by
  unfold occupationMeasure
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure]
  have hm : Measurable (fun xa : E × A => ENNReal.ofReal (b xa.1)) :=
    (hbm.comp measurable_fst).ennreal_ofReal
  refine tsum_congr fun k => ?_
  rw [lintegral_map hm (meas_graph M π hπ k), smul_eq_mul]

theorem occ_D_le (M : MarkovDecisionModel E A) (b : E → ℝ) (hb1 : ∀ x, 1 ≤ b x)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (p : Measure E) :
    occupationMeasure M π p M.D ≤
      ∑' k, ENNReal.ofReal (M.β ^ k) * ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k) := by
  unfold occupationMeasure
  rw [Measure.sum_apply _ M.hD_meas]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  gcongr
  calc (Measure.map (fun x => (x, π k x)) (stateLaw M π p k)) M.D
      ≤ (Measure.map (fun x => (x, π k x)) (stateLaw M π p k)) Set.univ := measure_mono (Set.subset_univ _)
    _ = (stateLaw M π p k) Set.univ := by
        rw [Measure.map_apply (meas_graph M π hπ k) MeasurableSet.univ]; rfl
    _ = ∫⁻ _, 1 ∂(stateLaw M π p k) := by simp
    _ ≤ ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k) := by
        apply lintegral_mono; intro x
        simpa using ENNReal.ofReal_le_ofReal (hb1 x)

theorem occ_sum_le (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (p : Measure E) :
    ∑' k, ENNReal.ofReal (M.β ^ k) * ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k) ≤
      (∫⁻ x, ENNReal.ofReal (b x) ∂p) / ENNReal.ofReal (1 - M.β * αb) := by
  have hβ0 := M.hβ0
  calc ∑' k, ENNReal.ofReal (M.β ^ k) * ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k)
      ≤ ∑' k, ENNReal.ofReal (M.β * αb) ^ k * ∫⁻ x, ENNReal.ofReal (b x) ∂p := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [ENNReal.ofReal_mul hβ0.le, mul_pow, ← ENNReal.ofReal_pow hβ0.le, mul_assoc]
        gcongr
        exact lint_sl_le M b cr αb hb π hπ p k
    _ = (1 - ENNReal.ofReal (M.β * αb))⁻¹ * ∫⁻ x, ENNReal.ofReal (b x) ∂p := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    _ = (∫⁻ x, ENNReal.ofReal (b x) ∂p) / ENNReal.ofReal (1 - M.β * αb) := by
        rw [ENNReal.ofReal_sub _ (mul_nonneg hβ0.le hb.hαb), ENNReal.ofReal_one, div_eq_mul_inv,
          mul_comm]

theorem occ_Mb' (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (p : Measure E)
    (hpb : ∫⁻ x, ENNReal.ofReal (b x) ∂p < ⊤) : occupationMeasure M π p ∈ Mb M b := by
  constructor
  · rw [← measure_add_measure_compl M.hD_meas, occ_compl M π hπ p, add_zero]
  · rw [occ_lint_b M b hb.hb_meas π hπ p]
    refine (occ_sum_le M b cr αb hb hαb π hπ p).trans_lt ?_
    refine ENNReal.div_lt_top hpb.ne ?_
    have : 0 < 1 - M.β * αb := by linarith
    exact (ENNReal.ofReal_pos.2 this).ne'

theorem occ_ident' (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαb : M.β * αb < 1)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (p : Measure E)
    (hpb : ∫⁻ x, ENNReal.ofReal (b x) ∂p < ⊤) (v : E → ℝ) (hv : v ∈ IBb b) :
    ∫ xa, (v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)) ∂(occupationMeasure M π p) = ∫ x, v x ∂p := by
  have hβ0 := M.hβ0
  have hMb := occ_Mb' M b cr αb hb hαb π hπ p hpb
  have hgI := integrable_gv M b cr αb hb hb1 _ hMb v hv
  obtain ⟨hvm, c, hc, hvc⟩ := hv
  have hIk : ∀ k, ∫⁻ x, ENNReal.ofReal (b x) ∂(stateLaw M π p k) < ⊤ := fun k =>
    (lint_sl_le M b cr αb hb π hπ p k).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hpb)
  have hbI : ∀ k, Integrable b (stateLaw M π p k) := fun k =>
    ⟨hb.hb_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hb.hb_nonneg)).2 (hIk k)⟩
  have hbint : ∀ k, ∫ x, b x ∂(stateLaw M π p k) ≤
      αb ^ k * (∫⁻ x, ENNReal.ofReal (b x) ∂p).toReal := by
    intro k
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb.hb_nonneg)
      hb.hb_meas.aestronglyMeasurable]
    have := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hpb).ne
      (lint_sl_le M b cr αb hb π hπ p k)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.hαb] at this
  have hvI : ∀ k, Integrable v (stateLaw M π p k) := fun k =>
    ((hbI k).const_mul c).mono' hvm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hvc x)
  have hwI : ∀ k, Integrable (fun x => ∫ x', v x' ∂(M.Q (x, π k x))) (stateLaw M π p k) := fun k =>
    ((hbI k).const_mul (c * αb)).mono'
      ((hvm.stronglyMeasurable.integral_kernel).comp_measurable
        (meas_graph M π hπ k)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        have := int_bound M b cr αb hb v c hc hvc (x, π k x) ((hπ k).2 x)
        rw [Real.norm_eq_abs]
        calc _ ≤ _ := this
          _ = _ := by ring)
  have hstep : ∀ k, ∫ x, (∫ x', v x' ∂(M.Q (x, π k x))) ∂(stateLaw M π p k) =
      ∫ x, v x ∂(stateLaw M π p (k + 1)) := by
    intro k
    have hφ : Measurable (fun x : E => (x, π k x)) := measurable_id.prodMk (hπ k).1
    obtain ⟨K, hK⟩ : ∃ K : Kernel E E, ∀ x, K x = M.Q (x, π k x) :=
      ⟨M.Q.comap _ hφ, fun x => Kernel.comap_apply _ _ _⟩
    have hKf : (fun x => M.Q (x, π k x)) = ⇑K := by funext x; rw [hK]
    have e : stateLaw M π p (k + 1) = (K ∘ₖ Kernel.const Unit (stateLaw M π p k)) () := by
      rw [← Measure.comp_eq_comp_const_apply]
      show (stateLaw M π p k).bind (fun x => M.Q (x, π k x)) = _
      rw [hKf]
    have hi : Integrable v ((K ∘ₖ Kernel.const Unit (stateLaw M π p k)) ()) := e ▸ hvI (k + 1)
    rw [e, Kernel.integral_comp hi, Kernel.const_apply]
    simp only [hK]
  have hgm : StronglyMeasurable (fun xa : E × A => v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)) :=
    (hvm.comp measurable_fst).stronglyMeasurable.sub
      (stronglyMeasurable_const.mul hvm.stronglyMeasurable.integral_kernel)
  have hterm : ∀ k, ∫ xa, (v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa))
      ∂(ENNReal.ofReal (M.β ^ k) • (stateLaw M π p k).map (fun x => (x, π k x))) =
      M.β ^ k * ∫ x, v x ∂(stateLaw M π p k) -
        M.β ^ (k + 1) * ∫ x, v x ∂(stateLaw M π p (k + 1)) := by
    intro k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hβ0.le k),
      integral_map (meas_graph M π hπ k).aemeasurable hgm.aestronglyMeasurable,
      smul_eq_mul, integral_sub (hvI k) ((hwI k).const_mul _), integral_const_mul, hstep]
    ring
  have hs := (hasSum_integral_measure (μ := fun k =>
    ENNReal.ofReal (M.β ^ k) • (stateLaw M π p k).map (fun x => (x, π k x))) hgI).tendsto_sum_nat
  simp_rw [hterm] at hs
  set F : ℕ → ℝ := fun k => M.β ^ k * ∫ x, v x ∂(stateLaw M π p k) with hF
  have hs' : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (F i - F (i + 1)))
      Filter.atTop (nhds (∫ xa, (v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa))
        ∂(occupationMeasure M π p))) := hs
  simp_rw [Finset.sum_range_sub'] at hs'
  have hF0 : Filter.Tendsto F Filter.atTop (nhds 0) := by
    set I0 := (∫⁻ x, ENNReal.ofReal (b x) ∂p).toReal
    have hlim : Filter.Tendsto (fun n => c * I0 * (M.β * αb) ^ n) Filter.atTop (nhds 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hβ0.le hb.hαb) hαb
      simpa using this.const_mul (c * I0)
    refine squeeze_zero_norm (fun n => ?_) hlim
    have ha : ‖∫ x, v x ∂(stateLaw M π p n)‖ ≤ c * ∫ x, b x ∂(stateLaw M π p n) := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((hbI n).const_mul c)
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hvc x)
    have hb' := hbint n
    simp only [hF, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hβ0] at ha ⊢
    calc M.β ^ n * |∫ x, v x ∂(stateLaw M π p n)|
        ≤ M.β ^ n * (c * (αb ^ n * I0)) := by
          gcongr; exact ha.trans (mul_le_mul_of_nonneg_left hb' hc)
      _ = c * I0 * (M.β * αb) ^ n := by ring
  have := tendsto_nhds_unique hs' (tendsto_const_nhds.sub hF0)
  rw [this]
  simp [hF, stateLaw]

end OccZDAux

open OccZDAux in
theorem solution {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ) (hb : IsBoundingFunction M b cr αb)
    (hb1 : ∀ x, 1 ≤ b x) (hαb : M.β * αb < 1) (IMs : Set (E → ℝ))
    (hIM : IsClosedSubspaceOf b IMs) (hbIM : b ∈ IMs)
    (p : Measure E) (hpb : ∫⁻ x, ENNReal.ofReal (b x) ∂p < ⊤)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) :
    BauerleRiederMDP.LPDuality.occupationMeasure M π p M.Dᶜ = 0 ∧
      BauerleRiederMDP.LPDuality.occupationMeasure M π p M.D ≤
        ∑' k, ENNReal.ofReal (M.β ^ k) * ∫⁻ x, ENNReal.ofReal (b x) ∂(BauerleRiederMDP.LPDuality.stateLaw M π p k) ∧
      ∑' k, ENNReal.ofReal (M.β ^ k) * ∫⁻ x, ENNReal.ofReal (b x) ∂(BauerleRiederMDP.LPDuality.stateLaw M π p k) =
        ∫⁻ xa, ENNReal.ofReal (b xa.1) ∂(BauerleRiederMDP.LPDuality.occupationMeasure M π p) ∧
      ∫⁻ xa, ENNReal.ofReal (b xa.1) ∂(BauerleRiederMDP.LPDuality.occupationMeasure M π p) ≤
        (∫⁻ x, ENNReal.ofReal (b x) ∂p) / ENNReal.ofReal (1 - M.β * αb) ∧
      BauerleRiederMDP.LPDuality.occupationMeasure M π p ∈ ZD M b IMs p :=
  ⟨occ_compl M π hπ p, occ_D_le M b hb1 π hπ p, (occ_lint_b M b hb.hb_meas π hπ p).symm,
    (occ_lint_b M b hb.hb_meas π hπ p).trans_le (occ_sum_le M b cr αb hb hαb π hπ p),
    occ_Mb' M b cr αb hb hαb π hπ p hpb,
    fun v hv => occ_ident' M b cr αb hb hb1 hαb π hπ p hpb v (hIM.1 hv)⟩
