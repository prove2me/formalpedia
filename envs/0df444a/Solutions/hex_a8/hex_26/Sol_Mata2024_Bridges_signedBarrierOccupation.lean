-- Prove2me | solution 1 for Mata2024.Bridges.signedBarrierOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:05:20.635032+00:00
-- url     : https://prove2.me/submissions/4b5cf633-ab8f-4c94-ac21-ded48f41a6af

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a b x : ℝ) (ha : 0 < a) (hb : Eligible M b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Ici 0)) :
    terminalReward M a x (barrier M b x) w =
      (fullOccupation M a x (barrier M b x) w : EReal) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := barrier M b x
  have hB := (Noba2021.reflection_exists P F N b x hb).1
  obtain ⟨Y,hY,hpath⟩ := Noba2021.Bridges.realReserveMeasurableCadlagVersion N π hB.1 x
  let Z (p : Ω×ℝ) := max 0 (min b (Y p))
  have hZ : Measurable Z := measurable_const.max (measurable_const.min hY)
  have hb₀ : 0 ≤ b := hb.elim (fun h => h.le) (fun h => h.1.symm.le)
  have hZb (p : Ω×ℝ) : Z p ∈ Icc 0 b :=
    ⟨le_max_left _ _,max_le hb₀ (min_le_left _ _)⟩
  have hEq : ∀ᵐ ω ∂P, ∀ t ≥ 0, Z (ω,t) = reserve M x π t.toNNReal ω := by
    filter_upwards [hpath,hB.2] with ω hp hband
    intro t ht
    have H := hband.1 t.toNNReal
    change Noba2021.reserve N x π t.toNNReal ω ∈ Icc 0 b at H
    dsimp [Z]
    rw [hp.1 t ht,min_eq_right H.2,max_eq_right H.1]
    rfl
  let μ := volume.restrict (Ici (0 : ℝ))
  have hE : Integrable (fun t : ℝ => Real.exp (-a*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
  let A (w : ℝ → ℝ) (p : Ω×ℝ) := Real.exp (-a*p.2)*w (Z p)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (hw.mono (show Icc 0 b ⊆ Ici 0 from fun _ hz => hz.1)))
  have hm : Continuous (fun x : ℝ => w (max 0 x)) :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hW : Measurable (fun p => w (Z p)) := by
    convert hm.measurable.comp hZ using 1
    funext p
    simp [max_eq_right (hZb p).1]
  have hmA : Measurable (A w) := ((Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_snd))).mul hW
  have hi : Integrable (A w) (P.prod μ) := by
    refine ((hE.mul_const C).comp_snd P).mono' hmA.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    unfold A
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (hZb p))) (Real.exp_nonneg _)
  have hRp : (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
      (Real.exp (-a*t) * w (reserve M x π t.toNNReal ω)) ∂volume ∂P) =
      ∫⁻ p, ENNReal.ofReal (A w p) ∂(P.prod μ) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (A w p)) (ENNReal.measurable_ofReal.comp hmA).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω ho
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change ENNReal.ofReal (Real.exp (-a*t) * w (reserve M x π t.toNNReal ω)) =
      ENNReal.ofReal (Real.exp (-a*t) * w (Z (ω,t)))
    rw [ho t ht]
  have hRm : (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal
      (-(Real.exp (-a*t) * w (reserve M x π t.toNNReal ω))) ∂volume ∂P) =
      ∫⁻ p, ENNReal.ofReal (-A w p) ∂(P.prod μ) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (-A w p)) (ENNReal.measurable_ofReal.comp hmA.neg).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω ho
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change ENNReal.ofReal (-(Real.exp (-a*t) * w (reserve M x π t.toNNReal ω))) =
      ENNReal.ofReal (-(Real.exp (-a*t) * w (Z (ω,t))))
    rw [ho t ht]
  have hmatch : fullOccupation M a x π w = ∫ p, A w p ∂(P.prod μ) := by
    rw [integral_prod _ hi]
    unfold fullOccupation occupation
    simp only [WithTop.coe_lt_top,if_true]
    apply integral_congr_ae
    filter_upwards [hEq] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change Real.exp (-a*t)*w (reserve M x π t.toNNReal ω) = Real.exp (-a*t)*w (Z (ω,t))
    rw [ho t ht]
  have hmfin : (∫⁻ p, ENNReal.ofReal (-A w p) ∂(P.prod μ)) ≠ ⊤ := by
    exact hi.neg.lintegral_lt_top.ne
  change terminalReward M a x π w = (fullOccupation M a x π w : EReal)
  rw [terminalReward,hRp,hRm,hmatch,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    EReal.coe_sub,EReal.coe_ennreal_toReal hi.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal hmfin]
