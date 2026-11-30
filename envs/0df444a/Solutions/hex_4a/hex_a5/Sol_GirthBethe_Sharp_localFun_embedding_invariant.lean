-- Prove2me | solution 1 for GirthBethe.Sharp.localFun_embedding_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:42:26.91788+00:00
-- url     : https://prove2.me/submissions/a9d14b72-a7a5-4b6b-8cb9-5a46ca5a9b68

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals
import Theorems.hex_d2.hex_56.Thm_GirthBethe_Sharp_anariRezaei_subset_formula

open Finset GirthBethe.Sharp

namespace GBx_LOC

/-- weight `k! (n-1-k)! / n!` -/
noncomputable def wt (k n : ℕ) : ℝ :=
  ((k.factorial * (n - 1 - k).factorial : ℕ) / (n.factorial : ℕ) : ℝ)

lemma wt_step (k n : ℕ) (h : k + 1 ≤ n) : wt k (n + 1) + wt (k + 1) (n + 1) = wt k n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  unfold wt
  have e1 : k + 1 + m + 1 - 1 - k = m + 1 := by omega
  have e2 : k + 1 + m + 1 - 1 - (k + 1) = m := by omega
  have e3 : k + 1 + m - 1 - k = m := by omega
  rw [e1, e2, e3]
  have e4 : k + 1 + m + 1 = (k + 1 + m) + 1 := rfl
  rw [e4, Nat.factorial_succ (k + 1 + m), Nat.factorial_succ m, Nat.factorial_succ k]
  have hpos : (0 : ℝ) < ((k + 1 + m).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  ring

/-- subset-form sum over a finset `s` -/
noncomputable def W {κ : Type*} [DecidableEq κ] (s : Finset κ) (r : κ → ℝ) : ℝ :=
  ∑ i ∈ s, r i * ∑ T ∈ (s.erase i).powerset, wt T.card s.card * Real.log (r i + ∑ j ∈ T, r j)

lemma W_insert_zero {κ : Type*} [DecidableEq κ] (s : Finset κ) (r : κ → ℝ) (x : κ)
    (hx : x ∉ s) (hr : r x = 0) : W (insert x s) r = W s r := by
  unfold W
  rw [sum_insert hx, hr, zero_mul, zero_add, card_insert_of_notMem hx]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  have hxi : x ≠ i := fun h => hx (h ▸ hi)
  rw [erase_insert_of_ne hxi, sum_powerset_insert (fun h => hx (mem_of_mem_erase h)), ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have hxT : x ∉ T := fun h => hx (mem_of_mem_erase (hT h))
  rw [card_insert_of_notMem hxT, sum_insert hxT, hr, zero_add, ← add_mul,
    wt_step T.card s.card ?_]
  have := card_le_card hT
  rw [card_erase_of_mem hi] at this
  have := card_pos.mpr ⟨i, hi⟩
  omega

lemma W_union_zero {κ : Type*} [DecidableEq κ] (s : Finset κ) (r : κ → ℝ) (D : Finset κ) :
    Disjoint s D → (∀ x ∈ D, r x = 0) → W (s ∪ D) r = W s r := by
  induction D using Finset.induction_on with
  | empty => intro _ _; rw [union_empty]
  | insert x D hxD ih =>
    intro hdis hr
    rw [disjoint_insert_right] at hdis
    rw [union_insert, W_insert_zero _ _ _ ?_ (hr x (mem_insert_self _ _)),
      ih hdis.2 (fun y hy => hr y (mem_insert_of_mem hy))]
    rw [mem_union, not_or]; exact ⟨hdis.1, hxD⟩

lemma sum_powerset_map {α β : Type*} [DecidableEq β] (f : α ↪ β) (s : Finset α)
    (g : Finset β → ℝ) :
    ∑ U ∈ (s.map f).powerset, g U = ∑ T ∈ s.powerset, g (T.map f) := by
  have : (s.map f).powerset = s.powerset.map ⟨fun T => T.map f, map_injective f⟩ := by
    ext U
    simp only [mem_powerset, mem_map, Function.Embedding.coeFn_mk]
    rw [subset_map_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  rw [this, sum_map]
  rfl

lemma W_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι ↪ κ) (s : Finset ι)
    (q : κ → ℝ) : W (s.map f) q = W s (q ∘ f) := by
  unfold W
  rw [sum_map, card_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [← map_erase, sum_powerset_map]
  refine sum_congr rfl fun T _ => ?_
  rw [card_map, sum_map]

lemma anari_eq_W {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    anariRezaei q = W univ q + compEntropy q := by
  rw [anariRezaei_subset_formula]
  unfold W wt
  rw [card_univ]

lemma sum_comp_emb {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι ↪ κ) (q : κ → ℝ)
    (hq : ∀ x, x ∉ Set.range f → q x = 0) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    ∑ i, φ (q (f i)) = ∑ x, φ (q x) := by
  classical
  rw [← sum_map univ f (fun x => φ (q x))]
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  have : x ∉ Set.range f := by
    rintro ⟨y, rfl⟩; exact hx (mem_map_of_mem f (mem_univ y))
  rw [hq x this, hφ]

end GBx_LOC

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : ι ↪ κ) (q : κ → ℝ) (hq : ∀ x, x ∉ Set.range f → q x = 0) :
    shannon (q ∘ f) = shannon q ∧ compEntropy (q ∘ f) = compEntropy q ∧
      localBethe (q ∘ f) = localBethe q ∧ anariRezaei (q ∘ f) = anariRezaei q ∧
      gammaFun (q ∘ f) = gammaFun q := by
  have hH : shannon (q ∘ f) = shannon q := by
    unfold shannon FuchsThesis.Types.entropy
    exact GBx_LOC.sum_comp_emb f q hq Real.negMulLog (by simp)
  have hC : compEntropy (q ∘ f) = compEntropy q := by
    unfold compEntropy
    exact GBx_LOC.sum_comp_emb f q hq (fun t => -((1 - t) * Real.log (1 - t))) (by simp)
  have hF : anariRezaei (q ∘ f) = anariRezaei q := by
    rw [GBx_LOC.anari_eq_W, GBx_LOC.anari_eq_W, hC, ← GBx_LOC.W_map]
    congr 1
    have hu : (univ : Finset κ) = univ.map f ∪ (univ \ univ.map f) := by
      rw [union_sdiff_of_subset (subset_univ _)]
    rw [hu, GBx_LOC.W_union_zero _ _ _ disjoint_sdiff]
    intro x hx
    apply hq
    rintro ⟨y, rfl⟩
    exact (mem_sdiff.mp hx).2 (mem_map_of_mem f (mem_univ y))
  refine ⟨hH, hC, ?_, hF, ?_⟩
  · unfold localBethe; rw [hH, hC]
  · unfold gammaFun; rw [hH, hC, hF]
