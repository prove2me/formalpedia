-- Prove2me | solution 1 for ProperEqExtensive.Sec21.pure_extreme
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:40:36.953656+00:00
-- url     : https://prove2.me/submissions/fe27db5a-a187-40db-a63b-a931b1012015

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem pure_extreme' (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    s ∈ Set.extremePoints ℝ T.seqPoly := by
  simp only [TFDP.pure, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨b, hbX, rfl⟩ := hs
  refine ⟨hbX, fun y hy z hz hseg => ?_⟩
  obtain ⟨p, q, hp, hq, hpq, hyz⟩ := hseg
  have hco : ∀ σ, y σ = T.toReal b σ ∧ z σ = T.toReal b σ := by
    intro σ
    have e : p * y σ + q * z σ = T.toReal b σ := by
      have := congrFun hyz σ
      simpa using this
    have hy0 := ((seqPoly_bounds T y hy).1 σ).1
    have hy1 := ((seqPoly_bounds T y hy).1 σ).2
    have hz0 := ((seqPoly_bounds T z hz).1 σ).1
    have hz1 := ((seqPoly_bounds T z hz).1 σ).2
    unfold TFDP.toReal at e ⊢
    split_ifs at e ⊢
    · constructor <;> nlinarith [mul_nonneg hp.le (sub_nonneg.2 hy1), mul_nonneg hq.le (sub_nonneg.2 hz1)]
    · constructor <;> nlinarith [mul_nonneg hp.le hy0, mul_nonneg hq.le hz0]
  exact funext fun σ => (hco σ).1

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    s ∈ Set.extremePoints ℝ T.seqPoly :=
  ProperEqExtensive.Sec21.pure_extreme' T s hs
