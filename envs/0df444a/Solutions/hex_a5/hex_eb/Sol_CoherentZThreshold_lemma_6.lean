-- Prove2me | solution 1 for CoherentZThreshold.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:57:51.513481+00:00
-- url     : https://prove2.me/submissions/ba6b7b42-67ee-4cbf-bfd7-e1cf86f3cebe

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology
namespace CoherentZThreshold

lemma czt6_walk {n m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (j0 : Fin n) (h0 : j0 ∈ S) :
    ∀ (a b : (S : Set (Fin n))) (p : ((adjGraph H).induce (S : Set (Fin n))).Walk a b),
      (∃ h : a.1 ∈ S, ((adjGraph H).induce (S : Set (Fin n))).Reachable ⟨j0, h0⟩ ⟨a.1, h⟩) →
      ∃ h : b.1 ∈ S, ((adjGraph H).induce (S : Set (Fin n))).Reachable ⟨j0, h0⟩ ⟨b.1, h⟩ := by
  intro a b p
  induction p with
  | nil => exact id
  | cons hadj p ih =>
    rename_i u v w
    rintro ⟨h, hr⟩
    apply ih
    refine ⟨v.2, ?_⟩
    exact hr.trans (SimpleGraph.Adj.reachable hadj)

lemma czt6_walk2 {n m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (j0 : Fin n) (h0 : j0 ∈ S) (γ : Finset (Fin n))
    (hγ : ∀ j, j ∈ γ ↔ ∃ h : j ∈ S, ((adjGraph H).induce (S : Set (Fin n))).Reachable ⟨j0, h0⟩ ⟨j, h⟩) :
    ∀ (a b : (S : Set (Fin n))) (p : ((adjGraph H).induce (S : Set (Fin n))).Walk a b)
      (ha : a.1 ∈ γ), ∃ hb : b.1 ∈ γ,
      ((adjGraph H).induce (γ : Set (Fin n))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  intro a b p
  induction p with
  | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | cons hadj p ih =>
    rename_i u v w
    intro ha
    have hv : v.1 ∈ γ := by
      rw [hγ] at ha ⊢
      obtain ⟨h, hr⟩ := ha
      exact ⟨v.2, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    obtain ⟨hb, hr⟩ := ih hv
    refine ⟨hb, ?_⟩
    have : ((adjGraph H).induce (γ : Set (Fin n))).Adj ⟨u.1, ha⟩ ⟨v.1, hv⟩ := hadj
    exact this.reachable.trans hr

lemma czt6_exists {n m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (j0 : Fin n) (h0 : j0 ∈ S) : ∃ γ, IsComponent H S γ ∧ j0 ∈ γ := by
  classical
  let γ : Finset (Fin n) := Finset.univ.filter fun j =>
    ∃ h : j ∈ S, ((adjGraph H).induce (S : Set (Fin n))).Reachable ⟨j0, h0⟩ ⟨j, h⟩
  have hγ : ∀ j, j ∈ γ ↔ ∃ h : j ∈ S, ((adjGraph H).induce (S : Set (Fin n))).Reachable ⟨j0, h0⟩ ⟨j, h⟩ := by
    intro j; simp [γ]
  have hj0 : j0 ∈ γ := (hγ j0).2 ⟨h0, SimpleGraph.Reachable.refl _⟩
  refine ⟨γ, ⟨?_, ⟨j0, hj0⟩, ?_, ?_⟩, hj0⟩
  · intro j hj; exact ((hγ j).1 hj).1
  · intro a b
    have ha := a.2
    have hb := b.2
    have ha' : a.1 ∈ γ := by simpa using ha
    have hb' : b.1 ∈ γ := by simpa using hb
    have key : ∀ x : Fin n, (hx : x ∈ γ) → ((adjGraph H).induce (γ : Set (Fin n))).Reachable ⟨j0, hj0⟩ ⟨x, hx⟩ := by
      intro x hx
      obtain ⟨h, hr⟩ := (hγ x).1 hx
      obtain ⟨p⟩ := hr
      obtain ⟨_, r⟩ := czt6_walk2 H S j0 h0 γ hγ _ _ p hj0
      exact r
    exact (key _ ha').symm.trans (key _ hb')
  · intro j hj j' hj' hadj
    rw [hγ] at hj ⊢
    obtain ⟨h, hr⟩ := hj
    refine ⟨hj', hr.trans ?_⟩
    exact SimpleGraph.Adj.reachable (show ((adjGraph H).induce (S : Set (Fin n))).Adj ⟨j, h⟩ ⟨j', hj'⟩ from hadj)


lemma czt6_ind {n : ℕ} (c : F2Vec n) : indicator (supp c) = c := by
  funext j
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  unfold indicator supp
  rcases h2 (c j) with h | h <;> simp [h]

lemma czt6_row {n m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S γ : Finset (Fin n))
    (hγ : IsComponent H S γ) (i : Fin m) (j0 : Fin n) (hj0 : j0 ∈ γ) (hH : H i j0 ≠ 0) :
    (H *ᵥ indicator γ) i = (H *ᵥ indicator S) i := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjS : j ∈ S
  · by_cases hHj : H i j = 0
    · simp [hHj]
    · have : j ∈ γ := by
        by_cases e : j0 = j
        · rw [← e]; exact hj0
        · refine hγ.2.2.2 j0 hj0 j hjS ?_
          simp only [adjGraph, SimpleGraph.fromRel_adj]
          exact ⟨e, Or.inl ⟨i, hH, hHj⟩⟩
      simp [indicator, this, hjS]
  · have : j ∉ γ := fun h => hjS (hγ.1 h)
    simp [indicator, this, hjS]

end CoherentZThreshold

theorem solution {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (c : CoherentZThreshold.F2Vec n) :
    C.HX *ᵥ c = 0 ↔ ∀ γ : Finset (Fin n), CoherentZThreshold.IsComponent C.HX (CoherentZThreshold.supp c) γ → C.HX *ᵥ CoherentZThreshold.indicator γ = 0 := by
  classical
  have hc : C.HX *ᵥ c = C.HX *ᵥ CoherentZThreshold.indicator (CoherentZThreshold.supp c) := by rw [CoherentZThreshold.czt6_ind]
  constructor
  · intro h γ hγ
    funext i
    by_cases hz : ∀ j ∈ γ, C.HX i j = 0
    · simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ γ
      · simp [hz j hj]
      · simp [CoherentZThreshold.indicator, hj]
    · push Not at hz
      obtain ⟨j0, hj0, hH⟩ := hz
      rw [CoherentZThreshold.czt6_row C.HX _ γ hγ i j0 hj0 hH, ← hc, h]
  · intro h
    funext i
    by_cases hz : ∀ j ∈ CoherentZThreshold.supp c, C.HX i j = 0
    · rw [hc]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ CoherentZThreshold.supp c
      · simp [hz j hj]
      · simp [CoherentZThreshold.indicator, hj]
    · push Not at hz
      obtain ⟨j0, hj0, hH⟩ := hz
      obtain ⟨γ, hγ, hjγ⟩ := CoherentZThreshold.czt6_exists C.HX (CoherentZThreshold.supp c) j0 hj0
      have := CoherentZThreshold.czt6_row C.HX _ γ hγ i j0 hjγ hH
      rw [hc, ← this, h γ hγ]

