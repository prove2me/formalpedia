-- Prove2me | solution 1 for GlobalTheory.SublevelFin.muF_sublevel_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:05:03.831231+00:00
-- url     : https://prove2.me/submissions/dbfbdb36-2071-4cef-8872-bfe2618ae9b3

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneLeMinorOfIsOrth
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFLtTopOfIsCompact
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Theorems.hex_32.hex_cf.Thm_GlobalTheory_SatFin_muF_sat_lt_top
import Theorems.hex_56.hex_d3.Thm_GlobalTheory_SublevelFin_entry_sq_le
import Theorems.hex_43.hex_d9.Thm_GlobalTheory_SublevelFin_isClosed_isOrth
import Theorems.hex_95.hex_6f.Thm_GlobalTheory_SublevelFin_minor_sq_le
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.SublevelFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : MeasInvStatement (E := E) → ∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ a : ℝ,
    muF X x0 {z | rhF X x0 z ≤ a} < ⊤ := by
  intro hI r X x0 h0 a
  set M : ℝ := Real.sqrt (((r : ℝ) + 1) * Real.exp a) with hM
  have hc : Continuous fun g : Frame X.Ψ r => rmul x0 g := by
    refine continuous_pi fun τ => ?_
    have hm : Continuous fun x : Frame X.Ψ r => mat x τ := continuous_apply τ
    exact continuous_const.matrix_mul hm
  have hK : IsCompact ((fun g : Frame X.Ψ r => rmul x0 g) '' Metric.closedBall 0 M ∩
      {x | IsOrth X x}) :=
    ((isCompact_closedBall _ _).image hc).inter_right (isClosed_isOrth X)
  have hfin := SatFin.muF_sat_lt_top hI r X x0 h0 _ hK fun x hx => IW.orth_mem_dom X x hx.2
  have hnull : muF X x0 (OmF X x0)ᶜ = 0 := by
    unfold muF
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (OntoB.isOpen_OmF X x0).measurableSet.compl]
    simp
  refine lt_of_le_of_lt (measure_mono (t := sat X x0 _ ∪ (OmF X x0)ᶜ) fun z ha => ?_)
    (measure_union_lt_top hfin (by rw [hnull]; exact ENNReal.zero_lt_top))
  by_cases hz : z ∈ OmF X x0
  swap
  · exact Or.inr hz
  obtain ⟨x, hx, b, hb, he⟩ := ortho_holds r X _ hz
  refine Or.inl ⟨hz, x, ⟨⟨fun τ i j => ((mat x0 τ)⁻¹ * mat x τ : Matrix (Fin r) (Fin r) ℂ) i j, ?_, ?_⟩, hx⟩,
    b, hb, he⟩
  · have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    refine mem_closedBall_zero_iff.2 ?_
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun τ => (pi_norm_le_iff_of_nonneg hM0).2 fun i =>
      (pi_norm_le_iff_of_nonneg hM0).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ((entry_sq_le X h0 hx τ i j).trans ?_)
    exact mul_le_mul_of_nonneg_left (minor_sq_le X h0 hx hb hz he ha τ) (by positivity)
  · funext τ
    have hu : IsUnit (mat x0 τ).det := isUnit_iff_ne_zero.mpr (ExF.det_ne_of_orth X h0 τ)
    exact Matrix.mul_nonsing_inv_cancel_left (mat x0 τ) (mat x τ) hu
