-- Prove2me | solution 1 for FriedgutCoalition.fact_2_4
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T19:02:14.000656+00:00
-- url     : https://prove2.me/submissions/4052260b-049a-4ea3-b181-26a3f6baa4c3

import Mathlib
import Definitions.hex_54.hex_68.Def_FriedgutCoalition_prodLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open FriedgutCoalition
open Classical

/-! **Step 1** of Fact 2.4 (trivial): `pushLaw f X` is, definitionally, the sum of `X`
over the fiber of `f` at `w`. -/
lemma push_eq_fiber_sum {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (f : Ω → Ω') (X : Ω → ℝ)
    (w : Ω') : pushLaw f X w = ∑ ω ∈ Finset.univ.filter (fun ω => f ω = w), X ω := by
  rfl

/-! **Step 2** (trivial): triangle inequality over a finite sum. -/
lemma fiber_tri {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ x ∈ s, (f x - g x)| ≤ ∑ x ∈ s, |f x - g x| := by
  calc
    _ = ‖∑ x ∈ s, (f x - g x)‖ := by rw [← Real.norm_eq_abs]
    _ ≤ ∑ x ∈ s, ‖f x - g x‖ := norm_sum_le s (fun x => f x - g x)
    _ = ∑ x ∈ s, |f x - g x| := by simp [Real.norm_eq_abs]

namespace P2MHole01_ac983d52
universe u_2 u_1
theorem solution {Ω : Type u_1} {Ω' : Type u_2} [inst : Fintype Ω] [inst_1 : Fintype Ω']
  (f : Ω → Ω') (g : Ω → ℝ) : ∑ w : Ω', ∑ ω : Ω with f ω = w, g ω = ∑ ω : Ω, g ω := by
  exact Finset.sum_fiberwise Finset.univ f g
end P2MHole01_ac983d52

-- riskiest
/-! **Step 3** (combinatorial reindexing): the fibers `{ω : f ω = w}` partition `univ`,
so summing over all `w` and then over each fiber is the plain sum over `Ω`. -/
lemma sum_fibers_eq_sum {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (f : Ω → Ω') (g : Ω → ℝ) :
    ∑ w : Ω', ∑ ω ∈ Finset.univ.filter (fun ω => f ω = w), g ω = ∑ ω : Ω, g ω := by
  (first | exact P2MHole01_ac983d52.solution f g | (apply P2MHole01_ac983d52.solution <;> assumption))

/-- **Fact 2.4** (data processing inequality; Chattopadhyay–Gurumukhani, arXiv:2609.16401 (held file sha256 51f298ff…), p.7). Let `Ω, Ω'` be
finite sets and `X, Y` distributions on `Ω` with `|X − Y| ≤ ε`. Then for every `f : Ω → Ω'`,
`|f(X) − f(Y)| ≤ ε`.

**Formalization Note.** Distributions are weight functions (`IsingLTL.BeliefProp.IsDistribution`),
`|· − ·|` is `IsingLTL.BeliefProp.tvDist` (`½ ℓ¹`), and `f(X)` is `pushLaw f X`. `ε` is any real,
as printed. -/
theorem solution {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (X Y : Ω → ℝ)
    (hX : IsingLTL.BeliefProp.IsDistribution X) (hY : IsingLTL.BeliefProp.IsDistribution Y)
    (ε : ℝ) (hXY : IsingLTL.BeliefProp.tvDist X Y ≤ ε) (f : Ω → Ω') :
    IsingLTL.BeliefProp.tvDist (pushLaw f X) (pushLaw f Y) ≤ ε := by
  have h2 : ∀ w : Ω',
      |pushLaw f X w - pushLaw f Y w| ≤ ∑ ω ∈ Finset.univ.filter (fun ω => f ω = w), |X ω - Y ω| := by
    intro w
    rw [push_eq_fiber_sum, push_eq_fiber_sum, ← Finset.sum_sub_distrib]
    exact fiber_tri (Finset.univ.filter (fun ω : Ω => f ω = w)) X Y
  have hsum : ∑ w : Ω', |pushLaw f X w - pushLaw f Y w| ≤ ∑ ω : Ω, |X ω - Y ω| := by
    calc
      _ ≤ ∑ w : Ω', ∑ ω ∈ Finset.univ.filter (fun ω => f ω = w), |X ω - Y ω| :=
          Finset.sum_le_sum (fun w _ => h2 w)
      _ = ∑ ω : Ω, |X ω - Y ω| := sum_fibers_eq_sum f (fun ω => |X ω - Y ω|)
  calc
    IsingLTL.BeliefProp.tvDist (pushLaw f X) (pushLaw f Y)
        = (∑ w : Ω', |pushLaw f X w - pushLaw f Y w|) / 2 := by
      rw [IsingLTL.BeliefProp.tvDist]
    _ ≤ (∑ ω : Ω, |X ω - Y ω|) / 2 := by linarith [hsum]
    _ = IsingLTL.BeliefProp.tvDist X Y := by rw [IsingLTL.BeliefProp.tvDist]
    _ ≤ ε := hXY
