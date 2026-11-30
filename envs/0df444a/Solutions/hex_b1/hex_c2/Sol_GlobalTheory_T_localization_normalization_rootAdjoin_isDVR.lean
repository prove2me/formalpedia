-- Prove2me | solution 1 for GlobalTheory.T.localization_normalization_rootAdjoin_isDVR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:29:14.039946+00:00
-- url     : https://prove2.me/submissions/e338556c-ae92-46cf-a649-7f4dcd193a3d

import Mathlib
import Definitions.hex_5f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVR
import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_14.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVRStatement
import Theorems.hex_cc.hex_ac.Thm_GlobalTheory_AbhFin_main
import Theorems.hex_ff.hex_d0.Thm_GlobalTheory_LocNormDVR_main
import Theorems.hex_fe.hex_33.Thm_GlobalTheory_NormFin_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal],
    ∃ _ : IsDomain (Localization.AtPrime Q), IsDiscreteValuationRing (Localization.AtPrime Q) := by
  first | (exact @GlobalTheory.LocNormDVR.main) | (exact GlobalTheory.LocNormDVR.main) | (intros; apply GlobalTheory.LocNormDVR.main  <;> assumption)
end _root_.GlobalTheory.T
