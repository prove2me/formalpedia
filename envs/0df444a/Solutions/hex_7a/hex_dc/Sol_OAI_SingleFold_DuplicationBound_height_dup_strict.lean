-- Prove2me | solution 1 for OAI.SingleFold.DuplicationBound.height_dup_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T18:17:21.794001+00:00
-- url     : https://prove2.me/submissions/cf08f337-b5af-401d-8a8a-40319041b196

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/SingleFold/Duplication.lean:L166-L188
-- (upload_full_project.md Phase 4): solution for node OAI.SingleFold.DuplicationBound.height_dup_strict. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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
import Theorems.hex_95.hex_9d.Thm_OAI_SingleFold_DuplicationBound_height_dup_lower
import Theorems.hex_5d.hex_ab.Thm_OAI_SingleFold_DuplicationBound_small_points

-- ---- from OAI.NumberTheory.SingleFold.Duplication ----
namespace OAI

namespace SingleFold.DuplicationBound

lemma height_dup_strict {x y : ℚ} (he : y^2=x^3-25*x) (hy : y ≠ 0) :
    height x < height (dupX x) := by
  have hx : x ≠ 0 := by intro h; rw [h] at he; simp at he; exact hy he
  have hs : x^2-25 ≠ 0 := by
    intro h
    have hh : y^2=0 := by linear_combination he+x*h
    exact hy (sq_eq_zero_iff.mp hh)
  by_cases hH : height x < 185
  · rcases small_points he hH with h|h|h|h|h|h|h
    · exact False.elim (hx h)
    · subst x; norm_num at hs
    · subst x; norm_num at hs
    · subst x; decide +kernel
    · subst x; decide +kernel
    · subst x; decide +kernel
    · subst x; decide +kernel
  · have hH' : 185 ≤ height x := by omega
    have hc : 6250000 < height x ^ 3 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hH' 3)
    have hhp : 0 < height x := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hc hhp
    have hmul' : 6250000*height x < height x^4 := by simpa [pow_succ] using hmul
    have hl := height_dup_lower x hx hs
    nlinarith only [hmul',hl]

end SingleFold.DuplicationBound

end OAI

-- ---- platform node ----
open OAI OAI.SingleFold OAI.SingleFold.DuplicationBound


theorem solution : type_of% @_root_.OAI.SingleFold.DuplicationBound.height_dup_strict := @_root_.OAI.SingleFold.DuplicationBound.height_dup_strict
