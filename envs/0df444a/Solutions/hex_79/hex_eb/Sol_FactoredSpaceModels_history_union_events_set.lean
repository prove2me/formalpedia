-- Prove2me | solution 1 for FactoredSpaceModels.history_union_events_set
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:14:53.299147+00:00
-- url     : https://prove2.me/submissions/9dc3e2c9-52f8-43df-a14a-64e328a10a92

import Theorems.hex_ff.hex_c9.Thm_FactoredSpaceModels_history_isLeast

open Finset FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}

private theorem history_generates {α : Type*} (X : Ω → α) (C : Set Ω) :
    Generates (ℋ X C) X C := (history_isLeast X C).1

private theorem history_minimal {α : Type*} (X : Ω → α) (C : Set Ω)
    (J : Finset I) (hJ : Generates J X C) : ℋ X C ⊆ J :=
  (history_isLeast X C).2 hJ

omit [Fintype I] in
/-- Disintegration is closed under union (Lemma A.1). -/
private theorem disintegrates_union (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) : Disintegrates (J ∪ K) C := by
  intro ω₁ ω₂ h₁ h₂
  have h₃ : merge K ω₁ ω₂ ∈ C := hK ω₁ ω₂ h₁ h₂
  have key : merge (J ∪ K) ω₁ ω₂ = merge J ω₁ (merge K ω₁ ω₂) := by
    ext i
    by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [merge, Finset.mem_union, hj, hk]
  rw [key]
  exact hJ _ _ h₁ h₃

omit [Fintype I] in
/-- Finite union of disintegrating sets disintegrates. -/
private theorem disintegrates_biUnion {α : Type*} [DecidableEq α] (f : α → Finset I)
    (C : Set Ω) (s : Finset α) (h : ∀ x ∈ s, Disintegrates (f x) C) :
    Disintegrates (s.biUnion f) C := by
  induction s using Finset.induction with
  | empty =>
    intro a b _ hb
    simpa [merge, show merge ∅ a b = b from funext (fun i => by simp [merge])] using hb
  | @insert a t hat ih =>
    rw [Finset.biUnion_insert]
    exact disintegrates_union _ _ _ (h a (Finset.mem_insert_self a t))
      (ih fun x hx => h x (Finset.mem_insert.mpr (Or.inr hx)))

/-- A factor belongs to a variable's history precisely when it belongs to
the history of one of its level sets. The value type need not be finite. -/
private theorem mem_history_iff_exists_event {α : Type*}
    (X : Ω → α) (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∃ x, i ∈ ℋₑ {ω | X ω = x} C := by
  classical
  let F : Finset (Finset I) :=
    Finset.univ.filter (fun J => ∃ x, J = ℋₑ {ω | X ω = x} C)
  have hxF (x : α) : ℋₑ {ω | X ω = x} C ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
  have hgen : Generates (F.biUnion id) X C := by
    refine ⟨disintegrates_biUnion id C F ?_, ?_⟩
    · intro J hJ
      obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hJ).2
      exact (history_generates (fun ω => (decide (X ω = x) : Bool)) C).1
    · intro ω₁ ω₂ h₁ h₂ hagree
      have h := (history_generates (fun ω => (decide (X ω = X ω₂) : Bool)) C).2
        ω₁ ω₂ h₁ h₂ (fun j hj =>
          hagree j (Finset.mem_biUnion.mpr ⟨_, hxF (X ω₂), hj⟩))
      simpa using h
  constructor
  · intro hi
    obtain ⟨J, hJ, hiJ⟩ := Finset.mem_biUnion.mp (history_minimal X C _ hgen hi)
    obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hJ).2
    exact ⟨x, hiJ⟩
  · rintro ⟨x, hx⟩
    apply history_minimal _ C (ℋ X C) ?_ hx
    exact ⟨(history_generates X C).1, fun ω₁ ω₂ h₁ h₂ hagree =>
      congrArg (fun a => (decide (a = x) : Bool))
        ((history_generates X C).2 ω₁ ω₂ h₁ h₂ hagree)⟩

/-- A variable's history is the union of the histories of its level sets,
including when its value type is infinite. -/
theorem solution {α : Type*}
    (X : Ω → α) (C : Set Ω) :
    (ℋ X C : Set I) = ⋃ x, (ℋₑ {ω | X ω = x} C : Set I) := by
  ext i
  simpa only [Finset.mem_coe, Set.mem_iUnion] using mem_history_iff_exists_event X C i
