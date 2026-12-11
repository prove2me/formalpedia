-- Prove2me | solution 1 for HeisenbergDavenport.hprod_append
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:44.196006+00:00
-- url     : https://prove2.me/submissions/fcd39f60-30cb-4762-958a-79e178559750

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (l1 l2 : List HElem) :
    hprod k (l1 ++ l2) = hmul k (hprod k l1) (hprod k l2) := by
  have hone_l : ∀ v : HElem, hmul k hone v = v := by
    intro v; cases v; simp only [hmul, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩
  have hassoc : ∀ u v w : HElem, hmul k (hmul k u v) w = hmul k u (hmul k v w) := by
    intro u v w; cases u; cases v; cases w; simp only [hmul, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩
  induction l1 with
  | nil => simp only [List.nil_append, hprod, hone_l]
  | cons g gs ih => simp only [List.cons_append, hprod, ih, hassoc]
