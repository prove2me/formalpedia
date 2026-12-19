-- Prove2me | solution 1 for MixedEFM.PolyAlg.forced_assignment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:16:03.973566+00:00
-- url     : https://prove2.me/submissions/23959925-26fb-4b56-a371-7e7f92b654f2

import Theorems.hex_cb.hex_17.Thm_MixedEFM_PolyAlg_extend_perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

namespace MixedEFM.PolyAlg.FA
open MixedEFM.PolyAlg

open Finset

abbrev Solver := List (List (Option ℚ × ℕ)) → List ℕ

def SolveSpec (solve : Solver) : Prop :=
  ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
    (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
    ∃ σ : Equiv.Perm (Fin N),
      solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) = List.ofFn (fun i => (σ i : ℕ)) ∧
      (∀ i, (w i (σ i)).isSome) ∧ ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
        ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
        (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧ ∑ i, c i (τ i) ≤ ∑ i, c i (σ i))

def gmat (N : ℕ) (ent : ℕ → ℕ → Option ℚ × ℕ) : List (List (Option ℚ × ℕ)) :=
  (List.range N).map (fun r => (List.range N).map (fun c => ent r c))

theorem map_range_ofFn {α : Type} (N : ℕ) (f : ℕ → α) :
    (List.range N).map f = List.ofFn (fun i : Fin N => f i) := by
  apply List.ext_getElem <;> simp

def Feas {N : ℕ} (ent : ℕ → ℕ → Option ℚ × ℕ) (τ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, (ent i (τ i)).1.isSome

def GV {N : ℕ} (ent : ℕ → ℕ → Option ℚ × ℕ) (τ : Equiv.Perm (Fin N)) : ℚ :=
  ∑ i : Fin N, (ent i (τ i)).1.getD 0

def GC {N : ℕ} (ent : ℕ → ℕ → Option ℚ × ℕ) (τ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ i : Fin N, (ent i (τ i)).2

theorem gadget_spec {solve : Solver} (hS : SolveSpec solve) (N : ℕ) (ent : ℕ → ℕ → Option ℚ × ℕ)
    (hfeas : ∃ τ : Equiv.Perm (Fin N), Feas ent τ) :
    ∃ σ : Equiv.Perm (Fin N), (∀ i : Fin N, (solve (gmat N ent)).getD i 0 = σ i) ∧ Feas ent σ ∧
      ∀ τ : Equiv.Perm (Fin N), Feas ent τ →
        GV ent τ < GV ent σ ∨ (GV ent τ = GV ent σ ∧ GC ent τ ≤ GC ent σ) := by
  obtain ⟨σ, hsol, hf, hopt⟩ := hS N (fun i j => (ent i j).1) (fun i j => (ent i j).2) hfeas
  have hm : gmat N ent = List.ofFn fun i : Fin N => List.ofFn fun j : Fin N =>
      ((ent i j).1, (ent i j).2) := by
    simp only [gmat, Prod.mk.eta]
    rw [map_range_ofFn]; congr 1; funext i; rw [map_range_ofFn]
  refine ⟨σ, fun i => ?_, hf, fun τ hτ => hopt τ hτ⟩
  rw [hm, hsol]; simp



open Finset

def forcedEnt (k : ℕ) (w : ℕ → ℕ → ℚ) (q a : ℕ) (r c : ℕ) : Option ℚ × ℕ :=
  if r < k then (if r = q ∧ c ≠ a then (none, 0) else (some (w c r), 0)) else (some 0, 0)

theorem forced_GV (N k : ℕ) (hk : k ≤ N) (w : ℕ → ℕ → ℚ) (q a : ℕ) (τ : Equiv.Perm (Fin N))
    (hf : Feas (forcedEnt k w q a) τ) :
    GV (forcedEnt k w q a) τ = ∑ r : Fin k, w (τ ⟨r, by omega⟩) r := by
  have hN : k + (N - k) = N := by omega
  unfold GV
  rw [← Fin.sum_congr' _ hN, Fin.sum_univ_add]
  simp only [Fin.cast, Fin.val_castAdd, Fin.val_natAdd]
  rw [Finset.sum_eq_zero (s := univ) (f := fun j : Fin (N - k) => _) ?z, add_zero]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h := hf ⟨r, by omega⟩
    simp only [forcedEnt, r.2, if_true] at h ⊢
    split
    · next hh => rw [if_pos hh] at h; simp at h
    · rfl
  · intro j _; simp [forcedEnt]

theorem forced_gen {solve : Solver} (hS : SolveSpec solve) (N k : ℕ) (hk : k ≤ N) (w : ℕ → ℕ → ℚ)
    (q : Fin k) (a : Fin N) :
    ∃ F : Fin k → Fin N, Function.Injective F ∧ F q = a ∧
      (∀ r : Fin k, (solve (gmat N (forcedEnt k w q a))).getD r 0 = F r) ∧
      ∀ G : Fin k → Fin N, Function.Injective G → G q = a →
        ∑ r : Fin k, w (G r) r ≤ ∑ r : Fin k, w (F r) r := by
  classical
  have hfeasτ : ∀ τ : Equiv.Perm (Fin N), Feas (forcedEnt k w q a) τ ↔
      ∀ i : Fin N, (i : ℕ) = q → τ i = a := by
    intro τ
    constructor
    · intro h i hi
      have := h i
      simp only [forcedEnt, show (i : ℕ) < k by omega, if_true] at this
      by_contra hne
      rw [if_pos ⟨hi, fun e => hne (Fin.ext e)⟩] at this; simp at this
    · intro h i
      simp only [forcedEnt]
      split_ifs with h1 h2
      · exact absurd (Fin.ext_iff.mp (h i h2.1)) h2.2
      · rfl
      · rfl
  let qN : Fin N := ⟨q, by omega⟩
  obtain ⟨σ, hsol, hσ, hopt⟩ := gadget_spec hS N (forcedEnt k w q a)
    ⟨Equiv.swap qN a, (hfeasτ _).mpr fun i hi => by
      rw [show i = qN from Fin.ext hi]; simp⟩
  let F : Fin k → Fin N := fun r => σ ⟨r, by omega⟩
  refine ⟨F, fun r r' e => ?_, (hfeasτ σ).mp hσ qN rfl, fun r => hsol ⟨r, by omega⟩, fun G hG hGq => ?_⟩
  · have := σ.injective e
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · -- extend G to a permutation
    let f : Fin N → Option (Fin N) := fun i => if h : (i : ℕ) < k then some (G ⟨i, h⟩) else none
    have hinj : ∀ i j x, f i = some x → f j = some x → i = j := by
      intro i j x hi hj
      simp only [f] at hi hj
      split_ifs at hi hj with h1 h2
      simp only [Option.some.injEq] at hi hj
      have := hG (hi.trans hj.symm)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    obtain ⟨τ, hτ, -⟩ := extend_perm f hinj (fun _ => False) (fun _ => False) (by simp)
    have hτG : ∀ r : Fin k, τ ⟨r, by omega⟩ = G r := fun r =>
      hτ _ _ (by simp only [f, r.2, dif_pos])
    have hτf : Feas (forcedEnt k w q a) τ := (hfeasτ τ).mpr fun i hi => by
      have e : i = ⟨(q : ℕ), by omega⟩ := Fin.ext hi
      rw [e, hτG q, hGq]
    have h1 := forced_GV N k hk w q a τ hτf
    have h2 := forced_GV N k hk w q a σ hσ
    simp only [hτG] at h1
    have : GV (forcedEnt k w q a) τ ≤ GV (forcedEnt k w q a) σ := by
      rcases hopt τ hτf with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    rw [h1, h2] at this
    exact this


end MixedEFM.PolyAlg.FA

open MixedEFM.PolyAlg.FA in
theorem solution
    (solve : List (List (Option ℚ × ℕ)) → List ℕ)
    (hS : ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
      (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
      ∃ σ : Equiv.Perm (Fin N),
        solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) = List.ofFn (fun i => (σ i : ℕ)) ∧
        (∀ i, (w i (σ i)).isSome) ∧ ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
          ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
          (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧ ∑ i, c i (τ i) ≤ ∑ i, c i (σ i)))
    (N k : ℕ) (hk : k ≤ N) (w : ℕ → ℕ → ℚ) (q : Fin k) (a : Fin N) :
    ∃ F : Fin k → Fin N, Function.Injective F ∧ F q = a ∧
      (∀ r : Fin k, (solve ((List.range N).map fun r => (List.range N).map fun c =>
          if r < k then (if r = (q : ℕ) ∧ c ≠ (a : ℕ) then ((none : Option ℚ), 0) else (some (w c r), 0))
          else (some 0, 0))).getD r 0 = F r) ∧
      ∀ G : Fin k → Fin N, Function.Injective G → G q = a →
        ∑ r : Fin k, w (G r) r ≤ ∑ r : Fin k, w (F r) r :=
  forced_gen (solve := solve) hS N k hk w q a
