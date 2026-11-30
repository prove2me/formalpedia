-- Prove2me | solution 1 for Kyprianou.Ch01.evalIntegerWalkAtWithTopTime
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:35:24.118631+00:00
-- url     : https://prove2.me/submissions/883299ab-aed5-4c77-aaf4-16c38888dfc5

import Mathlib
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Evaluate a jointly measurable integer walk at a jointly measurable `WithTop` time:
    return `0` on `{τ = ⊤}` and `X_τ` on `{τ < ⊤}`. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℤ)
    (hX : Measurable (fun p : Ω × ℝ≥0 => X p.2 p.1))
    (τ : Ω × ℝ≥0 → WithTop ℝ≥0)
    (hτ : Measurable τ) :
    Measurable
      (fun p : Ω × ℝ≥0 =>
        match τ p with
        | none => (0 : ℤ)
        | some s => X s p.1) := by
  -- Rewrite the `Option`-style match as an `ite` on `{τ = ⊤}`.
  let f : Ω × ℝ≥0 → ℤ :=
    fun p => if τ p = ⊤ then (0 : ℤ) else X ((τ p).untopD 0) p.1
  have hEq : (fun p : Ω × ℝ≥0 =>
        match τ p with
        | none => (0 : ℤ)
        | some s => X s p.1) = f := by
    funext p
    dsimp [f]
    by_cases htop : τ p = ⊤
    · -- `⊤` is `none` in the Option encoding of `WithTop`
      rw [if_pos htop, htop]
    · rw [if_neg htop]
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 htop
      -- `↑s` is `some s`; `untopD` recovers `s`
      rw [← hs, WithTop.untopD_coe]
  rw [hEq]
  have htop : MeasurableSet {p : Ω × ℝ≥0 | τ p = ⊤} :=
    hτ (measurableSet_singleton ⊤)
  refine Measurable.ite htop measurable_const ?_
  have hcoord : Measurable (fun p : Ω × ℝ≥0 => (p.1, (τ p).untopD 0)) :=
    measurable_fst.prodMk (hτ.untopD 0)
  exact hX.comp hcoord
