-- Prove2me | solution 1 for ssc_d1_modulus_selection
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:44.939504+00:00
-- url     : https://prove2.me/submissions/706df9ef-876b-4471-adfe-1311a0ff382c

import Definitions.hex_52.hex_36.Def_SscModulusSelection
import Definitions.hex_c9.hex_16.Def_SscWordOrder
import Theorems.hex_74.hex_80.Thm_ssc_d1_combined_factor_words

open Ssc.D1 Ssc.WordCode Ssc.WordCode.WordSearch

private theorem marked {α : Type} (xs : List α) (p : α→Bool) (enc : α→List Bool) :
    ((xs.find? p).elim [] (fun z=>true::enc z)).headD false=xs.any p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a with
    | false => simpa only [List.find?_cons,List.any_cons,h,Bool.false_eq_true,if_false,Bool.false_or] using ih
    | true => simp [h]

private theorem test {n} (w : Fin n→Bool) (fuel : List Bool) (enough : fuel.length=2^n) :
    ModulusSelection.irreducible (List.ofFn w) fuel= !(hasWordFactor w) := by
  unfold ModulusSelection.irreducible
  rw [List.length_ofFn,enough,WordOrder.find,marked]
  exact congrArg Bool.not (ssc_d1_combined_factor_words w)

/-- The nested searches return the first irreducible modulus in precisely the order
used by the contraction recursion. -/
theorem solution (e : ℕ) (width fuel : List Bool) (size : width.length=e) (amount : fuel.length=2^e) :
    ModulusSelection.selectWord width fuel=((selectModulus e).map List.ofFn).getD [] := by
  unfold ModulusSelection.selectWord
  rw [size,amount,WordOrder.find]
  have predicate : (fun x : Fin e→Bool=>ModulusSelection.irreducible (List.ofFn x) fuel)=(fun x=> !(hasWordFactor x)) :=
    funext (fun x=>test x fuel amount)
  rw [predicate,←selectModulus]
  cases selectModulus e <;> rfl
