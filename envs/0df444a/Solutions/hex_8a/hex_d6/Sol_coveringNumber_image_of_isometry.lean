-- Prove2me | solution 1 for coveringNumber_image_of_isometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:10.912522+00:00
-- url     : https://prove2.me/submissions/a045790e-2187-458d-a397-80c0010eceab

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_79.hex_15.Thm_coveringNumber_image_le_of_nonexpansive

set_option autoImplicit false
variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
theorem _root_.solution {f : A → B} (hf : Isometry f) (hbij : Function.Bijective f)
    {eps : ℝ} (s : Set A) :
    coveringNumber eps (f '' s) = coveringNumber eps s := by
  apply le_antisymm
  · -- Forward: coveringNumber (f '' s) ≤ coveringNumber s
    haveI : DecidableEq B := Classical.decEq B
    have h1Lip : ∀ x y : A, dist (f x) (f y) ≤ dist x y := fun x y => by
      rw [hf.dist_eq]
    exact coveringNumber_image_le_of_nonexpansive h1Lip
  · -- Backward: coveringNumber s ≤ coveringNumber (f '' s)
    by_cases hcover : coveringNumber eps (f '' s) = ⊤
    · simp [hcover]
    push Not at hcover
    have hne : {m : WithTop ℕ | ∃ t : Finset B, IsENet t eps (f '' s) ∧ (t.card : WithTop ℕ) = m}.Nonempty := by
      by_contra hemp
      have : coveringNumber eps (f '' s) = ⊤ := by
        unfold coveringNumber
        simp only [Set.not_nonempty_iff_eq_empty.mp hemp, WithTop.sInf_empty]
      exact hcover this
    have hmem := csInf_mem hne
    obtain ⟨t, ht_net, ht_card⟩ := hmem
    haveI : DecidableEq A := Classical.decEq A
    obtain ⟨g, hfg⟩ := hbij.2.hasRightInverse
    let t' : Finset A := t.image g
    have ht'_net : IsENet t' eps s := by
      intro x hx
      have hfx : f x ∈ f '' s := Set.mem_image_of_mem f hx
      have hcover_fx := ht_net hfx
      rw [Set.mem_iUnion₂] at hcover_fx ⊢
      obtain ⟨y, hy_mem, hfx_ball⟩ := hcover_fx
      refine ⟨g y, Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall] at hfx_ball ⊢
      calc dist x (g y) = dist (f x) (f (g y)) := (hf.dist_eq x (g y)).symm
        _ = dist (f x) y := by rw [hfg y]
        _ ≤ eps := hfx_ball
    calc coveringNumber eps s ≤ t'.card := coveringNumber_le_card ht'_net
      _ ≤ t.card := by exact_mod_cast Finset.card_image_le
      _ = coveringNumber eps (f '' s) := ht_card
