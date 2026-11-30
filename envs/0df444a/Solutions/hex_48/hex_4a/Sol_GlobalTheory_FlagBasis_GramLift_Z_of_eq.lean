-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.Z_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:09.972713+00:00
-- url     : https://prove2.me/submissions/2552a4bc-33f7-4596-a1a5-51a384c145fb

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
theorem _root_.solution {a b : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (h : a = b) (hb : ZMod' I g b) : ZMod' I g a := h ▸ hb
end GlobalTheory.FlagBasis.GramLift
