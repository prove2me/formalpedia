-- Prove2me | solution 2 for BackreferenceMatching.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-01T19:41:15.294501+00:00
-- url     : https://prove2.me/submissions/215ced3c-ee6f-4e6f-a470-653c217b3423

import Theorems.hex_3c.hex_ed.Thm_BackreferenceMatching_normalization_correct_size
import Theorems.hex_a3.hex_fd.Thm_BackreferenceMatching_normalization_machine

open BackreferenceMatching

theorem solution (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), 0 < c ∧
      ∀ e : Expr q, BoundedUse 1 e → NormalizesWithin p a c e := by
  obtain ⟨p,a,c,emits⟩ := normalization_machine q
  refine ⟨p,a,max c 5,by omega,?_⟩
  intro e he
  obtain ⟨sz,_,eqv⟩ := normalization_correct_size q e
  obtain ⟨t,hp,ht⟩ := emits e he
  refine ⟨normalize e,t,hp,ht.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),?_,eqv he⟩
  obtain ⟨hk,hr,hs⟩ := sz
  have quad := Nat.mul_le_mul_right (e.size^2) (Nat.le_max_right c 5)
  have lin := Nat.mul_le_mul_right e.size (Nat.le_max_right c 5)
  refine ⟨hk.trans quad, hr.trans quad, ?_⟩
  intro branch hm
  obtain ⟨ha,hb,hcc,hd⟩ := hs branch hm
  exact ⟨ha.trans quad,hb.trans lin,hcc.trans quad,hd.trans lin⟩
