-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.Z_addR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:02:08.337456+00:00
-- url     : https://prove2.me/submissions/aa07473d-55dd-4af6-898c-1bfc8b0d1da5

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution {x y z : VA I} (h : ZMod' I g (hA I x y)) (h' : ZMod' I g (hA I x z)) :
    ZMod' I g (hA I x (y + z)) := by
  rw [hA_add_right]; exact Z_add I g h h'
end GlobalTheory.FlagBasis.GramLift
