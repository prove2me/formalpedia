-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.Z_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:44.115715+00:00
-- url     : https://prove2.me/submissions/fc47ad07-1175-4ef6-aad1-0d7ebe201a99

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
import Theorems.hex_2c.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sig
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm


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
theorem _root_.solution {x y : VA I} (h : ZMod' I g (hA I x y)) : ZMod' I g (hA I y x) := by
  rw [hA_symm]; exact Z_sig I g h
end GlobalTheory.FlagBasis.GramLift
