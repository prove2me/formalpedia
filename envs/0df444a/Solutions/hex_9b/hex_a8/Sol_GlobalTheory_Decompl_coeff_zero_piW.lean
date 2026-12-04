-- Prove2me | solution 1 for GlobalTheory.Decompl.coeff_zero_piW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:14:47.330782+00:00
-- url     : https://prove2.me/submissions/74ac5dcb-13f6-4b2e-b703-b84da1ef9e56

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Decompl
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) :
    (inclW l (piW AI s)).coeff 0 = algebraMap (OCb l) (Cb l) (AI.εroot s - 1) := by
  rw [inclW, WittVector.map_coeff, piW, ← WittVector.constantCoeff_apply, map_sub, map_one,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
end GlobalTheory.Decompl
