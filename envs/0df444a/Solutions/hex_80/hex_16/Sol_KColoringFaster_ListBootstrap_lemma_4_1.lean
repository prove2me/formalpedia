-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:35:25.928434+00:00
-- url     : https://prove2.me/submissions/b048e391-978d-4dec-b4fa-70a9fdb956b1

import Theorems.hex_7d.hex_31.Thm_KColoringFaster_ListBootstrap_lemma_3_1
import Theorems.hex_45.hex_b0.Thm_KColoringFaster_ListBootstrap_seed_core

open Classical

open KColoringFaster.ListBootstrap CongruencyTU

theorem solution (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a < 2) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ Δ₁ : ℕ, ∃ CS : ℝ, CS < 2 ∧ ∃ c : ℝ, 0 < c ∧
      ((∃ c' : ℝ, 0 < c' ∧ RandDecides encList ListInstance.n (MaxListLE (k - 1)) ListColorable
          (fun I => a ^ I.n) (expErr c') (expErr c')) →
        ∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr c I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) := by
  obtain ⟨β₀, hβ, Δ₁, CS, hCS, c, hc, himp⟩ := seed_core k hk a ha1 ha2
  refine ⟨β₀, hβ, Δ₁, CS, hCS, c, hc, fun ⟨c', hc', hdec⟩ => himp ?_⟩
  have hDom : ∀ I, MaxListLE (k - 1) I → ∀ v, ∀ col ∈ I.L v,
      MaxListLE (k - 1) (restrictAt I v col) := by
    intro I hI v col _ (u : Fin I.n)
    show (Function.update I.L v {col} u).card ≤ k - 1
    by_cases huv : u = v
    · subst huv; simp; omega
    · rw [Function.update_of_ne huv]; exact hI u
  exact lemma_3_1 (MaxListLE (k - 1)) hDom (fun n => a ^ n) (fun n => one_le_pow₀ ha1) c' hc' hdec
