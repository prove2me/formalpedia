-- Prove2me | solution 1 for PI.PairCorankPos.W.gram_fvec
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:55:25.106819+00:00
-- url     : https://prove2.me/submissions/38a9aade-3cbd-4122-ac0b-7a26cf3578b3

import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix

section
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem aux_symm (x y : S.V) : star (S.hT x y) = S.hT y x := S.herm.eq x y

theorem aux_gram {T : E} (F : FlagG S r T) (a a' : Fin (r + 1)) :
    S.hT (F.fvec a) (F.fvec a') = if a = Fin.last r ∧ a' = Fin.last r then -T else 0 := by
  unfold Formalism.MainNotions.S.FlagG.fvec
  induction a using Fin.lastCases with
  | last =>
    induction a' using Fin.lastCases with
    | last => rw [Fin.snoc_last, F.z_norm]; simp
    | cast j =>
      rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (fun h => Fin.castSucc_ne_last j h.2), ← aux_symm, F.z_orth, star_zero]
  | cast i =>
    rw [if_neg (fun h => Fin.castSucc_ne_last i h.1), Fin.snoc_castSucc]
    induction a' using Fin.lastCases with
    | last => rw [Fin.snoc_last, F.z_orth]
    | cast j => rw [Fin.snoc_castSucc, F.e_iso]

end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem _root_.solution {S : HSpace E} {r : ℕ} {T : E} (F : FlagG S r T) (c i : Fin (r + 1)) :
    S.hT (F.fvec c) (F.fvec i) = if c = Fin.last r ∧ i = Fin.last r then -T else 0  := by
  exact aux_gram F c i

