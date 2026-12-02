-- Prove2me | solution 1 for GlobalTheory.MinorRatioNear.norm_entry_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:18.259168+00:00
-- url     : https://prove2.me/submissions/4c74143d-8f17-4e0e-aa9c-dd3d61f67a59

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Theorems.hex_8a.hex_2d.Thm_GlobalTheory_MinorRatioNear_neg_sum_rows
import Theorems.hex_76.hex_88.Thm_GlobalTheory_MinorRatioNear_det_block_ne_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.MinorRatioNear
namespace GlobalTheory.MinorRatioNear
theorem _root_.solution {r p : ℕ} (hp : p ≤ r) {g : Matrix (Fin r) (Fin r) ℂ}
    (h : g * sgnMat r p * gᴴ = sgnMat r p) (i : Fin p) (a : Fin r) :
    ‖((g.submatrix (Fin.castLE hp) (Fin.castLE hp))⁻¹ * g.submatrix (Fin.castLE hp) id) i a‖ ≤ 1 := by
  set A := g.submatrix (Fin.castLE hp) (Fin.castLE hp) with hA
  have hu : IsUnit A.det := (det_block_ne_zero hp h).isUnit
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hu
  by_cases ha : (a : ℕ) < p
  · have : (A⁻¹ * g.submatrix (Fin.castLE hp) id) i a = (A⁻¹ * A) i ⟨a, ha⟩ := rfl
    rw [this, hinv, Matrix.one_apply]
    split_ifs <;> simp
  · have hs := neg_sum_rows hp h (A⁻¹ i)
    have e1 : ∀ j, (A⁻¹ i ᵥ* A) j = (1 : Matrix (Fin p) (Fin p) ℂ) i j := fun j => by
      rw [← hinv]; rfl
    rw [← hA] at hs
    have e2 : ∑ j : Fin p, ‖(A⁻¹ i ᵥ* A) j‖ ^ 2 = 1 := by
      simp only [e1]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
      · simp
    have h2 : 0 ≤ ∑ j, ‖A⁻¹ i j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have h3 : ‖(A⁻¹ i ᵥ* g.submatrix (Fin.castLE hp) id) a‖ ^ 2 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ (a : ℕ) < p),
        ‖(A⁻¹ i ᵥ* g.submatrix (Fin.castLE hp) id) a‖ ^ 2 :=
      Finset.single_le_sum (f := fun a => ‖(A⁻¹ i ᵥ* g.submatrix (Fin.castLE hp) id) a‖ ^ 2)
        (fun _ _ => by positivity) (by simpa using ha)
    have h4 : ‖(A⁻¹ i ᵥ* g.submatrix (Fin.castLE hp) id) a‖ ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h4
end GlobalTheory.MinorRatioNear
