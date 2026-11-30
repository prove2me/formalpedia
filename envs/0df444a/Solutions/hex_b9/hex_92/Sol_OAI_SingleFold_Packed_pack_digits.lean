-- Prove2me | solution 1 for OAI.SingleFold.Packed.pack_digits
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:08:57.404967+00:00
-- url     : https://prove2.me/submissions/80b227fb-43de-47fc-a958-737ed1daf99d

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed

open OAI OAI.SingleFold OAI.SingleFold.Packed
theorem h49_pack_mod (B k x : ℕ) : ∑ t ∈ Finset.range k, x/B^t%B*B^t = x % B^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]; ring

theorem solution {B k x : ℕ} (hB : 0 < B) (hx : x < B^k) : pack B k (digit B x)=x := by
  unfold pack digit
  rw [h49_pack_mod, Nat.mod_eq_of_lt hx]

