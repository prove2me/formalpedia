-- Prove2me | solution 1 for FiniteEnergyPlane.exists_countable_loopClose_cover_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T22:29:40.311846+00:00
-- url     : https://prove2.me/submissions/436d35d3-86d7-49ce-a979-c4087a6764d8

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_6b.hex_60.Thm_FiniteEnergyPlane_exists_countable_close_cover_puncturedDisk
import Mathlib.Topology.ContinuousMap.SecondCountableSpace



namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- The restriction of a loop to `[0, 1]`, as a continuous map (`0` if the loop is not continuous). -/
noncomputable def N15LRestrict (c : ℝ → ℂ) : C(Set.Icc (0 : ℝ) 1, ℂ) := by
  classical
  exact if h : Continuous c then ⟨fun x => c x, h.comp continuous_subtype_val⟩ else 0

theorem N15L_dist_lt_of_norm_lt {c d : ℝ → ℂ} (hc : Continuous c ∧ Function.Periodic c 1)
    (hd : Continuous d ∧ Function.Periodic d 1) {η : ℝ} (hη : 0 < η)
    (h : ‖N15LRestrict c - N15LRestrict d‖ < η) (t : ℝ) : dist (c t) (d t) < η := by
  have hx : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h' := (ContinuousMap.norm_lt_iff _ hη).1 h ⟨Int.fract t, hx⟩
  simp only [N15LRestrict, dif_pos hc.1, dif_pos hd.1, ContinuousMap.sub_apply,
    ContinuousMap.coe_mk] at h'
  have hf : ∀ e : ℝ → ℂ, Function.Periodic e 1 → e (Int.fract t) = e t := fun e he => by
    have h1 := he.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h1
    rw [Int.fract]
    exact h1
  rw [← hf c hc.2, ← hf d hd.2, dist_eq_norm]
  exact h'

theorem exists_countable_loopClose_cover_puncturedDisk_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    {Λ : Type} [NormedAddCommGroup Λ] [TopologicalSpace.SeparableSpace Λ]
    (B : Set (Λ × Finset ℂ × (ℂ → V n)))
    (hB : ∀ b ∈ B, (b.2.1 : Set ℂ) ⊆ ball 0 1 ∧ ContinuousOn b.2.2 (closedBall 0 1 \ b.2.1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ b.2.1, b.2.2 z ≠ 0) ∧
      ∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))
    (L : Λ × Finset ℂ × (ℂ → V n) → ℝ → ℂ)
    (hL : ∀ b ∈ B, Continuous (L b) ∧ Function.Periodic (L b) 1)
    (ε : Λ × Finset ℂ × (ℂ → V n) → ℝ) (hε : ∀ b ∈ B, 0 < ε b) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η) ∧
      ∀ t : ℝ, dist (L b t) (L s t) < η := by
  -- enlarge the parameter space by the restricted loop
  let f : Λ × Finset ℂ × (ℂ → V n) → (Λ × C(Set.Icc (0 : ℝ) 1, ℂ)) × Finset ℂ × (ℂ → V n) :=
    fun b => ((b.1, N15LRestrict (L b)), b.2)
  let g : (Λ × C(Set.Icc (0 : ℝ) 1, ℂ)) × Finset ℂ × (ℂ → V n) → Λ × Finset ℂ × (ℂ → V n) :=
    fun b' => (b'.1.1, b'.2)
  have hgf : ∀ b, g (f b) = b := fun _ => rfl
  obtain ⟨S', hS'B, hS'c, hS'cov⟩ := exists_countable_close_cover_puncturedDisk H hH C hQ (f '' B)
    (by rintro _ ⟨b, hb, rfl⟩; exact hB b hb) (ε ∘ g)
    (by rintro _ ⟨b, hb, rfl⟩; exact hε b hb)
  refine ⟨g '' S', ?_, hS'c.image g, ?_⟩
  · rintro _ ⟨_, hs', rfl⟩
    obtain ⟨s, hs, rfl⟩ := hS'B hs'
    exact hs
  · intro b hb
    obtain ⟨s', hs', η, hη, hηε, hpp, hends, hfar⟩ := hS'cov (f b) ⟨b, hb, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hS'B hs'
    refine ⟨s, ⟨f s, hs', rfl⟩, η, hη, hηε, ?_, hends, hfar, ?_⟩
    · exact (norm_fst_le _).trans_lt hpp
    · exact N15L_dist_lt_of_norm_lt (hL b hb) (hL s hs) hη ((norm_snd_le _).trans_lt hpp)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    {Λ : Type} [NormedAddCommGroup Λ] [TopologicalSpace.SeparableSpace Λ]
    (B : Set (Λ × Finset ℂ × (ℂ → V n)))
    (hB : ∀ b ∈ B, (b.2.1 : Set ℂ) ⊆ ball 0 1 ∧ ContinuousOn b.2.2 (closedBall 0 1 \ b.2.1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ b.2.1, b.2.2 z ≠ 0) ∧
      ∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))
    (L : Λ × Finset ℂ × (ℂ → V n) → ℝ → ℂ)
    (hL : ∀ b ∈ B, Continuous (L b) ∧ Function.Periodic (L b) 1)
    (ε : Λ × Finset ℂ × (ℂ → V n) → ℝ) (hε : ∀ b ∈ B, 0 < ε b) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η) ∧
      ∀ t : ℝ, dist (L b t) (L s t) < η :=
  exists_countable_loopClose_cover_puncturedDisk_aux H hH C hQ B hB L hL ε hε
