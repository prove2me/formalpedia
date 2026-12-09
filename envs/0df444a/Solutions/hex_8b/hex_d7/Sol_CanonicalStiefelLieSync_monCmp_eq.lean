-- Prove2me | solution 1 for CanonicalStiefelLieSync.monCmp_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:17:03.302322+00:00
-- url     : https://prove2.me/submissions/6bd8dee8-12dd-44a2-b2f2-7fb7e19ad831

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_8a.hex_dd.Thm_CanonicalStiefelLieSync_natCmp_eq_iff

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (a b : Mon4) (h : monCmp a b = .eq) : a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [monCmp] at h
  cases h0 : natCmp a0 b0 <;> simp only [h0] at h
  · cases h
  · have e0 := natCmp_eq_iff a0 b0 h0
    cases h1 : natCmp a1 b1 <;> simp only [h1] at h
    · cases h
    · have e1 := natCmp_eq_iff a1 b1 h1
      cases h2 : natCmp a2 b2 <;> simp only [h2] at h
      · cases h
      · have e2 := natCmp_eq_iff a2 b2 h2
        have e3 := natCmp_eq_iff a3 b3 h
        subst e0; subst e1; subst e2; subst e3; rfl
      · cases h
    · cases h
  · cases h
