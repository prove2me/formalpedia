-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitRWK.rwks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:01:00.664649+00:00
-- url     : https://prove2.me/submissions/723856f8-c756-4862-bdfe-bc1c90971d50

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_db.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilMaxCompactFixedVector
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRWK_indicator_eq_phiS
import Theorems.hex_90.hex_23.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRWK_rW_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRWK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
namespace GlobalTheory.CompanionTheory.SphTheta.SplitRWK
theorem _root_.solution : Ad3.K.GL2LocalData.SRep → Ad3.K.QuadraticBaseChangeGL3.Th.RWKS := by
  intro _ F _ _ _ _ _ _ _ χ hc h1 hcond k hdet hk
  have hχ : IsStd χ := ⟨hc, h1, hcond⟩
  rw [indicator_eq_phiS]
  funext z
  have hd : k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hdet
  exact rW_fix hχ (hk 0 0) (hk 0 1) (hk 1 0) (hk 1 1) hd z
end GlobalTheory.CompanionTheory.SphTheta.SplitRWK
