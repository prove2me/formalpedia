-- Prove2me | solution 1 for Mata2024.Bridges.occupationWidthLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:26:40.741197+00:00
-- url     : https://prove2.me/submissions/30ed3509-e436-4fd4-b7a3-9892934f69f1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (θ x a b L : ℝ) (hθ : 0 < θ) (ha : Eligible M a) (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (hL : ∀ u ≥ 0, ∀ v ≥ u, |w v-w u| ≤ L*(v-u)) (hL0 : 0 ≤ L) :
    |fullOccupation M θ x (barrier M b x) w - fullOccupation M θ x (barrier M a x) w|
      ≤ L*(b-a)/θ := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := barrier M a x
  let ρ := barrier M b x
  have ha0 : 0 ≤ a := ha.elim (fun h => h.le) (fun h => h.1.symm.le)
  have hb : 0 < b := ha0.trans_lt hab
  have hB (c : ℝ) (hc : Eligible M c) :=
    (Noba2021.reflection_exists P F N c x hc).1
  have hRes (c : ℝ) (hc : Eligible M c) (hc0 : 0 ≤ c) :
      ∃ Z : Ω×ℝ → ℝ, Measurable Z ∧ (∀ p, Z p ∈ Icc 0 c) ∧
        ∀ᵐ ω ∂P, ∀ t ≥ 0, Z (ω,t) = reserve M x (barrier M c x) t.toNNReal ω := by
    let πc := barrier M c x
    obtain ⟨Y,hY,hpath⟩ := Noba2021.Bridges.realReserveMeasurableCadlagVersion N πc (hB c hc).1 x
    let Z (p : Ω×ℝ) := max 0 (min c (Y p))
    refine ⟨Z,measurable_const.max (measurable_const.min hY),fun p =>
      ⟨le_max_left _ _,max_le hc0 (min_le_left _ _)⟩,?_⟩
    filter_upwards [hpath,(hB c hc).2] with ω hp hband
    intro t ht
    have H := hband.1 t.toNNReal
    change Noba2021.reserve N x πc t.toNNReal ω ∈ Icc 0 c at H
    dsimp [Z]
    rw [hp.1 t ht,min_eq_right H.2,max_eq_right H.1]
    rfl
  obtain ⟨A,hA,hAr,hAe⟩ := hRes a ha ha0
  obtain ⟨B,hBm,hBr,hBe⟩ := hRes b (Or.inl hb) hb.le
  let μ := volume.restrict (Ici (0 : ℝ))
  have hDiff : ∀ᵐ p ∂(P.prod μ), B p - A p ∈ Icc 0 (b-a) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage (hBm.sub hA))).mpr
    filter_upwards [hAe,hBe,Noba2021.barrier_perturbation P F N a b x ha hab] with ω hA' hB' hGap
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change B (ω,t) - A (ω,t) ∈ Icc 0 (b-a)
    rw [hA' t ht,hB' t ht]
    exact hGap.2.2 t.toNNReal
  have hE : Integrable (fun t : ℝ => Real.exp (-θ*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0)
  let W (Z : Ω×ℝ → ℝ) (p : Ω×ℝ) := Real.exp (-θ*p.2)*w (Z p)
  have hInt (Z : Ω×ℝ → ℝ) (hZ : Measurable Z) (hZR : ∀ p, Z p ∈ Icc 0 b) :
      Integrable (W Z) (P.prod μ) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn (hw.mono (show Icc 0 b ⊆ Ici 0 from fun _ hz => hz.1)))
    have hm : Continuous (fun x : ℝ => w (max 0 x)) :=
      hw.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have hW : Measurable (fun p => w (Z p)) := by
      convert hm.measurable.comp hZ using 1
      funext p
      simp [max_eq_right (hZR p).1]
    have hmA : Measurable (W Z) := ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd))).mul hW
    refine ((hE.mul_const C).comp_snd P).mono' hmA.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    unfold W
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (hZR p))) (Real.exp_nonneg _)
  have hIA := hInt A hA (fun p => ⟨(hAr p).1,(hAr p).2.trans hab.le⟩)
  have hIB := hInt B hBm hBr
  have hR (c : ℝ) (Z : Ω×ℝ → ℝ) (hZ : Integrable (W Z) (P.prod μ))
      (hZ' : ∀ᵐ ω ∂P, ∀ t ≥ 0, Z (ω,t)=reserve M x (barrier M c x) t.toNNReal ω) :
      fullOccupation M θ x (barrier M c x) w = ∫ p, W Z p ∂(P.prod μ) := by
    rw [integral_prod _ hZ]
    unfold fullOccupation occupation
    simp only [WithTop.coe_lt_top,if_true]
    apply integral_congr_ae
    filter_upwards [hZ'] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change Real.exp (-θ*t)*w (reserve M x (barrier M c x) t.toNNReal ω) = Real.exp (-θ*t)*w (Z (ω,t))
    rw [ho t ht]
  rw [hR b B hIB hBe,hR a A hIA hAe,← integral_sub hIB hIA]
  have hId : Integrable (fun p : Ω×ℝ => Real.exp (-θ*p.2)*(L*(b-a))) (P.prod μ) :=
    (hE.mul_const _).comp_snd P
  have H := norm_integral_le_of_norm_le (f := fun p => W B p-W A p) hId
    (by filter_upwards [hDiff] with p hp
        rw [Real.norm_eq_abs]
        simp only [W,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
        have hh := hL _ (hAr p).1 _ (sub_nonneg.mp hp.1)
        exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hp.2 hL0)) (Real.exp_nonneg _))
  rw [Real.norm_eq_abs] at H
  refine H.trans_eq ?_
  rw [integral_prod _ hId]
  change (∫ _ : Ω, ∫ t : ℝ, Real.exp (-θ*t)*(L*(b-a)) ∂μ ∂P) = _
  rw [integral_const,probReal_univ,one_smul,integral_mul_const]
  unfold μ
  rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos hθ)]
  simp [div_eq_mul_inv,mul_comm]
