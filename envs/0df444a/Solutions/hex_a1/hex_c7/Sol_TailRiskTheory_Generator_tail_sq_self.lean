-- Prove2me | solution 1 for TailRiskTheory.Generator.tail_sq_self
-- status  : ACCEPTED   (disprove)
-- author  : @opfromthestart
-- created : 2026-12-13T05:26:38.319635+00:00
-- url     : https://prove2.me/submissions/89859344-6ff7-4eeb-bd44-30f4bab963f9

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model

/-!
# Disproof of `TailRiskTheory.Generator.tail_sq_self`

The statement (registered in an earlier session without hypotheses on `p`) says: for every
probability space, every `p : ℝ`, and every bounded `X`, there is a bounded `p`-tail
representative. This is false already at `p = 2` on a one-point space with `X = 0`:
the `p`-tail cdf `(F(x) - 2)_+ / (1 - 2)` is identically `0` (since `F ≤ 1 < 2`), while
the cdf of the constant-`0` risk at `0` is `1`. The required hypotheses are `0 < p < 1`
(and atomlessness for the realization itself); cf. `tail_realize_exists` (proved).
-/

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn)
open TailRiskSharing.TailConv (Linf)

/-- **Disproof.** Specialize to the one-point space, `p = 2`, and the zero risk: the
`p`-tail law collapses to `0` everywhere, but the zero risk has cdf `1` at `0`. -/
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (X : Ω → ℝ) (hX : X ∈ Linf P),
    ∃ LX ∈ Linf P, TailRiskTheory.Generator.IsPTailOf P p LX X) := by
  intro h
  -- one-point probability space, p = 2, X = 0
  have hX0 : (fun _ : Unit => (0 : ℝ)) ∈ Linf (Measure.dirac ()) :=
    ⟨measurable_const, 0, by filter_upwards with ω; simp⟩
  obtain ⟨LX, _hLXmem, htail⟩ := h (Ω := Unit) (Measure.dirac ()) 2 (fun _ => 0) hX0
  -- evaluate the tail identity at x = 0
  have h0 := htail 0
  -- LHS: distFn of the zero risk at 0 is 1
  have hLHS : distFn (Measure.dirac ()) (fun _ => (0 : ℝ)) 0 = 1 := by
    unfold distFn
    have hset : {ω : Unit | (fun _ => (0 : ℝ)) ω ≤ 0} = Set.univ := by
      ext ω
      simp
    rw [hset, measureReal_def, measure_univ]
    simp
  -- RHS: the p = 2 tail cdf at 0 is 0, because distFn ≤ 1 < 2
  have hRHS : TailRiskTheory.Generator.tailDistFn (Measure.dirac ()) 2 LX 0 = 0 := by
    unfold TailRiskTheory.Generator.tailDistFn
    have hle : distFn (Measure.dirac ()) LX 0 ≤ 1 := measureReal_le_one
    have hmax : max (distFn (Measure.dirac ()) LX 0 - 2) 0 = 0 :=
      max_eq_right (by linarith)
    rw [hmax]
    simp
  rw [hLHS, hRHS] at h0
  exact one_ne_zero h0

#print axioms solution
