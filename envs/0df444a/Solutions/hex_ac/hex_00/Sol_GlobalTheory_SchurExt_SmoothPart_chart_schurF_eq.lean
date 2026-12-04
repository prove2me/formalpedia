-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.chart_schurF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:09.702727+00:00
-- url     : https://prove2.me/submissions/1ab577b7-83a5-47fa-b53c-07df3a1e97c7

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_5c.hex_72.Thm_GlobalTheory_SchurExt_SmoothPart_map_Xof
import Theorems.hex_cc.hex_8b.Thm_GlobalTheory_SchurExt_SmoothPart_map_Yof
import Theorems.hex_0e.hex_9a.Thm_GlobalTheory_SchurExt_SmoothPart_map_Scof
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SchurExt_SmoothPart_map_Dof
import Theorems.hex_37.hex_72.Thm_GlobalTheory_SchurExt_SmoothPart_det_Scof
import Theorems.hex_ff.hex_e8.Thm_GlobalTheory_SchurExt_SmoothPart_isUnit_ad_iff
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_SchurExt_SmoothPart_apply_mkGL
import Theorems.hex_f8.hex_6d.Thm_GlobalTheory_SchurExt_SmoothPart_psi_split
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
    (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ)
    (g : GA E (m + r + 1 + 1)) (x : Lie E (m + r + 1 + 1)) (hx : IsUnit (Matrix.of x))
    (hD : IsUnit (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x)).det)
    (hDf : IsUnit (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E))).det) :
    chart (schurF β b₁ χ) g x =
      GlobalTheory.WhitBump.psiInf (Xof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) (Fin.last m) 0) *
      GlobalTheory.WhitBump.psiFin (Xof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) (Fin.last m) 0) *
      chart β (finGL E _ (mkGL (Scof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)))))
        (toL (Scof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x))) *
      chart b₁ (finGL E _ (mkGL (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)))))
        (toL (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x))) *
      ((χ (fun i j => Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) i j) : ℂ) *
        (open Classical in if ∀ i j, Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) i j ∈
          GroundTheory.Global.integralFiniteAdeles (𝓞 E) E then 1 else 0)) := by
  set M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E) :=
    ((g * infGL E _ hx.unit : GA E _) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) with hMdef
  have hMi : M.map (pInf E) = (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x := by
    have h1 : ((infGL E _ hx.unit : GA E _) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) = Matrix.of x :=
      (congrArg Units.val (pInf_infGL hx.unit)).trans hx.unit_spec
    rw [hMdef, Units.val_mul, Matrix.map_mul, h1]
  have hMf : M.map (pFin E) = (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E) := by
    have h1 : ((infGL E _ hx.unit : GA E _) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E) = 1 :=
      congrArg Units.val (pFin_infGL hx.unit)
    rw [hMdef, Units.val_mul, Matrix.map_mul, h1, Matrix.mul_one]
  have hDM : IsUnit (Dof M).det := by
    rw [isUnit_ad_iff, RingHom.map_det, RingHom.map_det]
    exact ⟨by rw [RingHom.mapMatrix_apply, map_Dof, hMi]; exact hD,
      by rw [RingHom.mapMatrix_apply, map_Dof, hMf]; exact hDf⟩
  have hSM : IsUnit (Scof M).det :=
    det_Scof M ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)) hDM
  rw [chart, dif_pos hx]
  change schurF β b₁ χ (g * infGL E _ hx.unit) = _
  rw [schurF]
  rw [if_pos hDM, psi_split, apply_mkGL β _ hSM, apply_mkGL b₁ _ hDM, chiF]
  have e1 : pInf E (Xof M (Fin.last m) 0) = Xof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) (Fin.last m) 0 := by
    rw [← hMi, ← map_Xof _ M hDM, Matrix.map_apply]
  have e2 : pFin E (Xof M (Fin.last m) 0) = Xof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) (Fin.last m) 0 := by
    rw [← hMf, ← map_Xof _ M hDM, Matrix.map_apply]
  have e3 : (Scof M).map (pFin E) = Scof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) := by
    rw [map_Scof _ M hDM, hMf]
  have e4 : (Scof M).map (pInf E) = Scof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) := by
    rw [map_Scof _ M hDM, hMi]
  have e5 : (Dof M).map (pFin E) = Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) := by
    rw [map_Dof, hMf]
  have e6 : (Dof M).map (pInf E) = Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) := by
    rw [map_Dof, hMi]
  have e7 : (fun i j => pInf E (Yof M i j)) = fun i j => Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) i j := by
    funext i j; rw [← hMi, ← map_Yof _ M hDM, Matrix.map_apply]
  have e8 : ∀ i j, pFin E (Yof M i j) = Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) i j := by
    intro i j; rw [← hMf, ← map_Yof _ M hDM, Matrix.map_apply]
  have e9 : (∀ i j, pFin E (Yof M i j) ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 E) E) =
      (∀ i j, Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) i j ∈
        GroundTheory.Global.integralFiniteAdeles (𝓞 E) E) :=
    propext (forall_congr' fun i => forall_congr' fun j => by rw [e8])
  rw [e1, e2, e3, e4, e5, e6, e7]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (e9 ▸ h1) h2
  · exact absurd (e9 ▸ h2) h1
  · ring
end GlobalTheory.SchurExt.SmoothPart
