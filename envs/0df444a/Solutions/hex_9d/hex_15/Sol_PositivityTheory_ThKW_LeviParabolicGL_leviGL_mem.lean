-- Prove2me | solution 1 for PositivityTheory.ThKW.LeviParabolicGL.leviGL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:54:04.768287+00:00
-- url     : https://prove2.me/submissions/5f8a1a0c-c41e-4c18-97bf-34bd3fc639b8

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Theorems.hex_84.hex_ee.Thm_PositivityTheory_ThKW_LeviParabolicGL_L_unitary
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LeviParabolicGL
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}
namespace PositivityTheory.ThKW.LeviParabolicGL
theorem _root_.solution (c : R →+* R) (hcc : ∀ x, c (c x) = x) {r : R} (hr : 2 * r = 1) {J : Matrix (Fin n) (Fin n) R}
    (hJ : (J.map c)ᵀ = J) (hJu : IsUnit J.det) (t : GL (Fin n) R) :
    leviGL c hr hJu t ∈ Formalism.UG.UJ c ((Matrix.fromBlocks J 0 0 (-J)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
  show Formalism.UG.cT c ((L c r J t.1 (t⁻¹).1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *
    (Matrix.fromBlocks J 0 0 (-J)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
    (L c r J t.1 (t⁻¹).1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
    (Matrix.fromBlocks J 0 0 (-J)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have e : Formalism.UG.cT c ((L c r J t.1 (t⁻¹).1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      (((L c r J t.1 (t⁻¹).1).map c)ᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  rw [e, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    L_unitary c hcc hr hJ hJu _ _ t.inv_mul]
end PositivityTheory.ThKW.LeviParabolicGL
