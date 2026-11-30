-- Prove2me | solution 1 for LiCriterion.tendsto_atTop_sub_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:54.573027+00:00
-- url     : https://prove2.me/submissions/534a320f-8dee-401d-bbc4-b55aebc3e248

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution {α : Type} [TopologicalSpace α] {l : Filter α}
    {f g : α → ℝ} (hf : Tendsto f l atTop) (hg : ∃ M, ∀ᶠ x in l, g x ≤ M) :
    Tendsto (fun x => f x - g x) l atTop := by
  refine tendsto_atTop.2 ?_
  intro A
  rcases hg with ⟨M, hM⟩
  have hf' : ∀ᶠ x in l, A + M + 1 ≤ f x := (tendsto_atTop.1 hf) (A + M + 1)
  filter_upwards [hf', hM] with x hxF hxG
  have : A ≤ f x - g x := by
    have : A + g x + 1 ≤ f x := by
      have : A + g x + 1 ≤ A + M + 1 := by linarith
      exact le_trans this hxF
    linarith
  exact this
end LiCriterion
