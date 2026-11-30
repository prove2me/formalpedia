-- Prove2me | solution 1 for LevelStatements.Ln03.Rs_transitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:48.328602+00:00
-- url     : https://prove2.me/submissions/4db86f13-af10-4c55-805b-306e9859eaf2

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Theorems.hex_dd.hex_8b.Thm_LevelStatements_Ln03_isPrimitiveRoot_pow_eq_pow_iff_zmod_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
private theorem mem_primitiveRoots_iff_isPrimitiveRoot {k : ℕ} (h0 : 0 < k) {ζ : LL} :
    ζ ∈ primitiveRoots k LL ↔ IsPrimitiveRoot ζ k := by
  first
  | exact mem_primitiveRoots h0
  | (haveI : NeZero k := ⟨h0.ne'⟩; exact mem_primitiveRoots)
end LevelStatements.Ln03
end

set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
namespace LevelStatements.Ln03
theorem _root_.solution (s : ℕ) {ξ η : LL} (hξ : ξ ∈ primitiveRoots (l ^ (s + 1)) LL)
    (hη : η ∈ primitiveRoots (l ^ (s + 1)) LL) :
    ∃! a : (ZMod (l ^ (s + 1)))ˣ, ξ ^ (a : ZMod (l ^ (s + 1))).val = η := by
  haveI : NeZero (l ^ (s + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have h0 : 0 < l ^ (s + 1) := pow_pos (Fact.out : l.Prime).pos _
  rw [mem_primitiveRoots_iff_isPrimitiveRoot h0] at hξ hη
  obtain ⟨i, -, hi⟩ : ∃ i < l ^ (s + 1), ξ ^ i = η := by
    first
    | exact hξ.eq_pow_of_pow_eq_one hη.pow_eq_one
    | exact hξ.eq_pow_of_pow_eq_one hη.pow_eq_one h0
  have hcop : i.Coprime (l ^ (s + 1)) := by
    first
    | exact (hξ.pow_iff_coprime h0 i).1 (hi ▸ hη)
    | exact (hξ.pow_iff_coprime i).1 (hi ▸ hη)
  refine ⟨ZMod.unitOfCoprime i hcop, ?_, ?_⟩
  · simp only [ZMod.coe_unitOfCoprime]
    rw [← hi, isPrimitiveRoot_pow_eq_pow_iff_zmod_eq hξ, ZMod.natCast_zmod_val]
  · intro b hb
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val (b : ZMod (l ^ (s + 1))),
      ← isPrimitiveRoot_pow_eq_pow_iff_zmod_eq hξ]
    exact hb.trans hi.symm
end LevelStatements.Ln03
