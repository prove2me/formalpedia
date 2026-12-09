-- Prove2me | solution 1 for DynBrooks.complete_fresh_coin_demand
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:51:09.231677+00:00
-- url     : https://prove2.me/submissions/ebcaf150-e1c9-41ef-859c-98be932032f5

import Definitions.hex_da.hex_8a.Def_DynBrooks_PartialCoinTrace

open DynBrooks

private def used (n : ℕ) (g : Fin n → ℕ) : Finset ℕ := Finset.univ.image g

private theorem exists_unused (n : ℕ) (g : Fin n → ℕ) : ∃ a : ℕ, a ∉ used n g :=
  (used n g).exists_notMem

private noncomputable def fill {w : ℕ} (g : CoinDemand w) : CoinRoute w :=
  fun n x => match g n x with
    | some a => a
    | none => Nat.find (exists_unused n (fun i : Fin n =>
        fill g i.val (fun j => x ⟨j.val,j.isLt.trans i.isLt⟩)))
termination_by n => n

private theorem filled_at {w : ℕ} (g : CoinDemand w) (ω : ℕ → BitVec w) (n : ℕ) :
    routeAddr (fill g) ω n =
      match demandAt g ω n with
      | some a => a
      | none => Nat.find (exists_unused n (fun i : Fin n => routeAddr (fill g) ω i.val)) := by
  unfold routeAddr demandAt
  rw [fill.eq_1]

private theorem previously {n a : ℕ} {f : ℕ → ℕ} :
    a ∈ used n (fun i : Fin n => f i.val) ↔ ∃ m < n, f m = a := by
  simp [used,Fin.exists_iff]

theorem solution {w : ℕ} (g : CoinDemand w) (hg : FreshDemand g) :
    ∃ f : CoinRoute w, (∀ ω, Function.Injective (routeAddr f ω)) ∧
      (∀ v, DemandMatches g (routedRead f v) v) ∧
      ∀ ω, (∃ n, demandAt g ω n = none) → Function.Surjective (routeAddr f ω) := by
  let f := fill g
  have whenAsked (ω : ℕ → BitVec w) (n a : ℕ) (h : demandAt g ω n = some a) :
      routeAddr f ω n = a := by rw [filled_at,h]
  have noRepeat (ω : ℕ → BitVec w) {m n : ℕ} (hmn : m < n) :
      routeAddr f ω m ≠ routeAddr f ω n := by
    cases h : demandAt g ω n with
    | some a =>
      obtain ⟨b,hb,hba⟩ := hg ω n a h m hmn
      rwa [whenAsked ω m b hb,whenAsked ω n a h]
    | none =>
      have hn := filled_at g ω n
      simp only [h] at hn
      intro he
      have hm := previously.mpr ⟨m,hmn,he⟩
      rw [show routeAddr f ω n = _ from hn] at hm
      exact Nat.find_spec (exists_unused n _) hm
  refine ⟨f,?_,?_,?_⟩
  · intro ω i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (noRepeat ω hij h).elim
    · exact hij
    · exact (noRepeat ω hij h.symm).elim
  · intro v n a ha
    have H := whenAsked (routedRead f v) n a ha
    change f n (fun t => routedRead f v t.val) = a at H
    rw [routedRead.eq_1,H]
  · intro ω ⟨t,ht⟩
    have stopped (n : ℕ) (hn : t ≤ n) : demandAt g ω n = none := by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact ht
      cases h : demandAt g ω n with
      | none => rfl
      | some a =>
        obtain ⟨b,hb,_⟩ := hg ω n a h t hlt
        simp [ht] at hb
    have covered (r : ℕ) : ∀ a < r, ∃ m < t+r, routeAddr f ω m = a := by
      induction r with
      | zero => omega
      | succ r ih =>
        intro a ha
        by_cases H : ∃ m < t+r, routeAddr f ω m = a
        · rcases H with ⟨m,hm,he⟩
          exact ⟨m,by omega,he⟩
        · have har : a = r := by
            by_contra h
            exact H (ih a (by omega))
          have hnone := stopped (t+r) (by omega)
          have he := filled_at g ω (t+r)
          simp only [hnone] at he
          let earlier := used (t+r) (fun i : Fin (t+r) => routeAddr f ω i.val)
          have ha' : a ∉ earlier := fun h => H (previously.mp h)
          have hle : routeAddr f ω (t+r) ≤ a := by
            rw [show routeAddr f ω (t+r) = _ from he]
            exact Nat.find_min' _ ha'
          have hge : a ≤ routeAddr f ω (t+r) := by
            by_contra! h
            obtain ⟨m,hm,heq⟩ := ih _ (by omega : routeAddr f ω (t+r) < r)
            exact noRepeat ω hm heq
          exact ⟨t+r,by omega,le_antisymm hle hge⟩
    intro a
    obtain ⟨m,_,he⟩ := covered (a+1) a (by omega)
    exact ⟨m,he⟩
