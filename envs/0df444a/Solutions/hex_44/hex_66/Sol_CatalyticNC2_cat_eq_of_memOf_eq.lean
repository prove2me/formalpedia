-- Prove2me | solution 1 for CatalyticNC2.cat_eq_of_memOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:14.243765+00:00
-- url     : https://prove2.me/submissions/2d8511a8-3e83-4501-962f-77be43eed4c1

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout

open CatalyticNC2

namespace CatalyticNC2.Sol_cat_eq_of_memOf_eq

lemma bit_eq (x y : Bool) {d1 : Decidable (x = true)} {d2 : Decidable (y = true)}
    (h : @ite (ZMod 2) (x = true) d1 1 0 = @ite (ZMod 2) (y = true) d2 1 0) : x = y := by
  by_cases hx : x = true <;> by_cases hy : y = true
  · rw [hx, hy]
  · rw [if_pos hx, if_neg hy] at h; exact absurd h (by decide)
  · rw [if_neg hx, if_pos hy] at h; exact absurd h (by decide)
  · rw [Bool.not_eq_true] at hx hy; rw [hx, hy]

end CatalyticNC2.Sol_cat_eq_of_memOf_eq

open CatalyticNC2.Sol_cat_eq_of_memOf_eq in
theorem solution (ly : Layout) (cat cat' : List Bool)
    (hbuf : (memOf ly cat).buf = (memOf ly cat').buf)
    (hbank : (memOf ly cat).bank = (memOf ly cat').bank)
    (hframe : ∀ a, ¬ ly.Used a → cat.getD a false = cat'.getD a false)
    (hlen : cat.length = cat'.length) :
    cat = cat' := by
  have key : ∀ a, cat.getD a false = cat'.getD a false := by
    intro a
    by_cases hu : ly.Used a
    · rcases hu with ⟨s, g, hs1, hs2, hg, rfl⟩ | ⟨s, j, g, X, σ, hs1, hs2, hj1, hj2, hg, hX, rfl⟩
      · have h := congrFun (congrArg Prod.fst (congrFun hbuf s)) ⟨g, hg⟩
        simp only [memOf, hs1, hs2, true_and] at h
        exact bit_eq _ _ h
      · have h := congrFun (congrFun (congrFun (congrArg Prod.snd
          (congrFun (congrFun hbank s) j)) ⟨g, hg⟩) X) σ
        simp only [memOf, hs1, hs2, hj1, hj2, hX, true_and] at h
        exact bit_eq _ _ h
    · exact hframe a hu
  refine List.ext_getElem hlen (fun i h1 h2 => ?_)
  have := key i
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
