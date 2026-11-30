-- Prove2me | solution 1 for P2M_RH_Formalism_MainNotions_N_Ks_mono_1c922fbd68a031a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:29.020288+00:00
-- url     : https://prove2.me/submissions/9019ea77-4abb-4fb3-8203-526660b8df87

import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_KsMono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N
theorem _root_.solution (K : FinExt l) {s s' : ℕ} (h : s ≤ s') : Ks K s ≤ Ks K s' := by
  unfold Ks
  refine sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ ?_) _
  intro x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hx' : x ^ (l ^ s) = 1 := hx
  show x ^ (l ^ (s + k)) = 1
  rw [pow_add, pow_mul, hx', one_pow]
end Formalism.MainNotions.N
