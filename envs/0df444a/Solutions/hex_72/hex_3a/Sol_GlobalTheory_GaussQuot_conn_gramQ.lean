-- Prove2me | solution 1 for GlobalTheory.GaussQuot.conn_gramQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:53.129249+00:00
-- url     : https://prove2.me/submissions/71780a40-6e47-4942-bd2a-2a92d45d4d04

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
import Theorems.hex_e5.hex_6d.Thm_GlobalTheory_GaussQuot_quotMap_mul_conj_orthLift
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_GaussQuot_orthLift_transpose_mul_eq
import Theorems.hex_99.hex_33.Thm_GlobalTheory_GaussQuot_mul_conj_orthLift
import Theorems.hex_00.hex_66.Thm_GlobalTheory_GaussQuot_mul_mdel_eq_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_2a.hex_7e.Thm_GlobalTheory_HermFrame_isUnit_det_quotGram
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_HermFrame_mdel_transpose
import Theorems.hex_16.hex_02.Thm_GlobalTheory_HermFrame_quotMap_mul_orthLift
import Theorems.hex_7c.hex_9d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_mContDiffAt_orthLift
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.GaussQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
namespace GlobalTheory.GaussQuot
theorem _root_.solution {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {x : V} (h1 : MContDiffAt 1 H x)
    (hh : (H x).IsHermitian) (hu : IsUnit (H x).det) (hs : IsUnit (subGram (H x)).det) (ξ : V) :
    conn (gramQ H) x ξ = quotMap m l * conn H x ξ * orthLift (H x) := by
  symm
  refine eq_conn_of_compatible (H := gramQ H) (z := x) (ξ := ξ)
    (show IsUnit (gramQ H x).det from isUnit_det_quotGram hu hs) ?_
  have hL : MContDiffAt 1 (fun y => orthLift (H y)) x := GlobalTheory.IndefiniteRowSideFullHecke.CovariantSecondFundamentalForm.mContDiffAt_orthLift h1 hs
  have hL' : MContDiffAt 1 (fun y => (orthLift (H y))ᴴᵀ) x := hL.conjTranspose.transpose
  have hev : gramQ H =ᶠ[𝓝 x] fun y => (orthLift (H y))ᵀ * H y * (orthLift (H y))ᴴᵀ := by
    filter_upwards [h1.subGram.eventually_isUnit hs] with y hy
    rw [orthLift_transpose_mul_eq hy, Matrix.mul_assoc, quotMap_mul_conj_orthLift, Matrix.mul_one]
    rfl
  have e0 : (mdel (fun y => orthLift (H y)) x ξ)ᵀ * H x * (orthLift (H x))ᴴᵀ = 0 := by
    rw [Matrix.mul_assoc, mul_conj_orthLift hh hs, ← Matrix.mul_assoc, ← transpose_mul,
      mul_mdel_eq_zero hL fun _ => quotMap_mul_orthLift _, transpose_zero, Matrix.zero_mul]
  have e2 : (orthLift (H x))ᵀ * H x * mdel (fun y => (orthLift (H y))ᴴᵀ) x ξ = 0 := by
    rw [orthLift_transpose_mul_eq hs, Matrix.mul_assoc,
      mul_mdel_eq_zero hL' fun _ => quotMap_mul_conj_orthLift _, Matrix.mul_zero]
  have e1 : mdel (gramQ H) x ξ = (orthLift (H x))ᵀ * mdel H x ξ * (orthLift (H x))ᴴᵀ := by
    rw [mdel_congr hev, mdel_mul (hL.transpose.mul h1) hL', mdel_mul hL.transpose h1, e2,
      zero_add, Matrix.add_mul, mdel_transpose, e0, add_zero]
  rw [e1, ← conn_transpose_mul hu, transpose_mul, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, mul_conj_orthLift hh hs]
  rfl
end GlobalTheory.GaussQuot
