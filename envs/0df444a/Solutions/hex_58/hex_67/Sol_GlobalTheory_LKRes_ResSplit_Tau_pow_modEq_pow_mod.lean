-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.Tau.pow_modEq_pow_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:35.385774+00:00
-- url     : https://prove2.me/submissions/42901830-c5cc-4003-9cff-b0affd5cbf47

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcd
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit GlobalTheory.LKRes.ResSplit.Tau
namespace GlobalTheory.LKRes.ResSplit.Tau
theorem _root_.solution (p r a : ℕ) (hp : 1 ≤ p) : p ^ a ≡ p ^ (a % r) [MOD p ^ r - 1] := by
  have h1 : p ^ r ≡ 1 [MOD p ^ r - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp)).2 dvd_rfl).symm
  have h2 := (Nat.ModEq.pow (a / r) h1).mul_left (p ^ (a % r))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h2
  exact h2
end GlobalTheory.LKRes.ResSplit.Tau
