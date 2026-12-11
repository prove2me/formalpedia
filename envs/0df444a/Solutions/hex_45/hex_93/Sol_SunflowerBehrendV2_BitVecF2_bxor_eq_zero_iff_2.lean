-- Prove2me | solution 2 for SunflowerBehrendV2.BitVecF2.bxor_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:58:03.803742+00:00
-- url     : https://prove2.me/submissions/ee4fb47a-2827-4493-ac75-b2239aef759f

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {b : Nat} (u v : BitVecF2 b) :
    bxor u v = zero b ↔ u = v := by
  induction u with
  | nil => cases v; simp [bxor, zero]
  | cons x rest ih =>
      cases v with | cons y rest' =>
      simp only [bxor, zero]
      constructor
      · intro h
        injection h with _ h1 h2
        have hxy : x = y := by cases x <;> cases y <;> simp at h1 <;> rfl
        have hrr : rest = rest' := (ih rest').mp h2
        subst hxy; subst hrr; rfl
      · intro h
        injection h with _ h1 h2
        subst h1; subst h2
        have hrr : bxor rest rest = zero _ := (ih rest).mpr rfl
        cases x <;> simp [hrr]
