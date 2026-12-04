-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.chart_schurF_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:48:57.284661+00:00
-- url     : https://prove2.me/submissions/0775926b-55b1-4905-84c5-1afded8be9fc

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SchurExt_SmoothPart_map_Dof
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_79.Thm_GlobalTheory_SchurExt_coe_mkGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {m r : ℕ}
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ)
    (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ) (C : Set (GA E (r + 1)))
    (hC : ∀ p, b₁ p ≠ 0 → ∃ u ∈ GlobalTheory.JSW.NA E (r + 1), u⁻¹ * p ∈ C)
    (g : GA E (m + r + 1 + 1)) (x : Lie E (m + r + 1 + 1)) (hx : IsUnit (Matrix.of x))
    (hK : (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x)).det ∉
      (fun c : GA E (r + 1) => pInf E (c : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)).det) '' C) :
    chart (schurF β b₁ χ) g x = 0 := by
  set M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E) :=
    ((g * infGL E _ hx.unit : GA E _) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) with hMdef
  have hMi : M.map (pInf E) = (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x := by
    have h1 : ((infGL E _ hx.unit : GA E _) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) = Matrix.of x :=
      (congrArg Units.val (pInf_infGL hx.unit)).trans hx.unit_spec
    rw [hMdef, Units.val_mul, Matrix.map_mul, h1]
  rw [chart, dif_pos hx]
  change schurF β b₁ χ (g * infGL E _ hx.unit) = 0
  rw [schurF]
  split_ifs with hDM
  · have hb : b₁ (mkGL (Dof M)) = 0 := by
      by_contra hne
      obtain ⟨u, hu, hc⟩ := hC _ hne
      apply hK
      refine ⟨_, hc, ?_⟩
      have hu1 : (u : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)).det = 1 := by
        rw [Matrix.det_of_upperTriangular (fun i j h => hu.1 i j h)]
        exact Finset.prod_eq_one fun i _ => hu.2 i
      have hu2 : ((u⁻¹ : GA E (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)).det = 1 := by
        have := congrArg Matrix.det (congrArg Units.val (inv_mul_cancel u))
        rw [Units.val_mul, Matrix.det_mul, hu1, mul_one, Units.val_one, Matrix.det_one] at this
        exact this
      change pInf E ((u⁻¹ * mkGL (Dof M) : GA E (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)).det = _
      rw [Units.val_mul, Matrix.det_mul, hu2, one_mul, coe_mkGL hDM, RingHom.map_det, RingHom.mapMatrix_apply,
        map_Dof, hMi]
    rw [hb]; ring
  · rfl
end GlobalTheory.SchurExt.SmoothPart
