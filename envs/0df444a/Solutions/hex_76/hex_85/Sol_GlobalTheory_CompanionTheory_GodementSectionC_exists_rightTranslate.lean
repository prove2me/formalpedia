-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementSectionC.exists_rightTranslate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:46.919731+00:00
-- url     : https://prove2.me/submissions/150020a2-9cd8-44c3-8b23-eddfd5d6271f

import Mathlib
import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementSectionC
open Ad3.K.LC
namespace GlobalTheory.CompanionTheory.GodementSectionC
theorem _root_.solution (h : GL (Fin 3) ℂ) (Ψ : Sw) :
    ∃ Ψ' : Sw, ∀ (X : M23) (q : Fin 2 → ℂ),
      Ψ' (X, q) = Ψ (Matrix.of.symm (Matrix.of X * (h : Matrix (Fin 3) (Fin 3) ℂ)), q) :=
  ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rightMulLin h).toContinuousLinearEquiv Ψ,
    fun _ _ => rfl⟩
end GlobalTheory.CompanionTheory.GodementSectionC
