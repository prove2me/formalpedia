-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.Bdd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:19:55.66245+00:00
-- url     : https://prove2.me/submissions/a580526e-367e-4094-a3c9-66defe38a1ec

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.Eis.Conv
namespace Bdd
theorem _root_.solution [Mul X] [ContinuousMul X] {f g : Q → X} (h : Bdd f) (h' : Bdd g) : Bdd fun q => f q * g q :=
  (h.prod h').map (g := fun x => x.1 * x.2) continuous_mul
end Bdd
end GlobalTheory.Eis.Conv
