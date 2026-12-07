-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SchwartzTranslateC.exists_rightTranslate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:22.280872+00:00
-- url     : https://prove2.me/submissions/4389551c-89f1-4629-95f2-2d42d174c18e

import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchwartzTranslateC
namespace GlobalTheory.CompanionTheory.SchwartzTranslateC
theorem _root_.solution :
    ∀ (h : GL (Fin 3) ℂ) (Ψ : Ad3.K.LC.Sw), ∃ Ψ' : Ad3.K.LC.Sw,
      ∀ (X : Ad3.K.LC.M23) (q : Fin 2 → ℂ),
        Ψ' (X, q) = Ψ (Matrix.of.symm (Matrix.of X * (h : Matrix (Fin 3) (Fin 3) ℂ)), q) := by
  intro h Ψ
  exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rightMulProd h) Ψ, fun X q => rfl⟩
end GlobalTheory.CompanionTheory.SchwartzTranslateC
