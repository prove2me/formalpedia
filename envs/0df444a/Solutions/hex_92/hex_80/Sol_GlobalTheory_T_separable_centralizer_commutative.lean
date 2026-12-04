-- Prove2me | solution 1 for GlobalTheory.T.separable_centralizer_commutative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:00:58.949038+00:00
-- url     : https://prove2.me/submissions/9682a3ee-b0a0-4efb-94f1-f9b95d951f21

import Mathlib
import Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutative
import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutativeStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (n r : ℕ), 0 < r →
    ∀ N : GL (Fin n) (GlobalTheory.LKRes.KQ p K r), N.val.charpoly.Separable →
    ∀ a ∈ Subgroup.centralizer {N}, ∀ b ∈ Subgroup.centralizer {N}, a * b = b * a := by
  first | (exact @GlobalTheory.LKRes.CentComm.centralizer_comm) | (exact GlobalTheory.LKRes.CentComm.centralizer_comm) | (intros; apply GlobalTheory.LKRes.CentComm.centralizer_comm  <;> assumption)
end _root_.GlobalTheory.T
