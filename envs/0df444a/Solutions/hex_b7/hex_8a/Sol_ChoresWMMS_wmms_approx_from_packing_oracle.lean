-- Prove2me | solution 1 for ChoresWMMS.wmms_approx_from_packing_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:07:22.916431+00:00
-- url     : https://prove2.me/submissions/77cb6475-99d0-4b03-ba4f-96c285c56119

import Theorems.hex_86.hex_2b.Thm_ChoresWMMS_wmms_le_iff_bin_packing
import Theorems.hex_52.hex_39.Thm_ChoresWMMS_wmms_dual_search

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (O : ℕ → Option (M → N))
    (hcomplete : ∀ k, (∃ B : M → N, ∀ l, I.cost i (bundle B l) ≤
        ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k / I.w i) * I.w l) → (O k).isSome)
    (hsound : ∀ k B, O k = some B → ∀ l, I.cost i (bundle B l) ≤
        (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k / I.w i) * I.w l) :
    ∃ k : ℕ, k ≤ ⌈((Fintype.card N : ℝ) - 1) / δ⌉₊ ∧ (O k).isSome ∧
      (∀ k' < k, (O k').isSome = false) ∧
      WMMS I i ≤ (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ∧
      (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ≤
        (1 + ε) * (1 + δ) * WMMS I i := by
  have hwi : 0 < I.w i := hI.1 i
  set L := I.w i * I.cost i univ / ∑ l, I.w l with hL
  obtain ⟨k, hk, hacc, hmin, h1, h2⟩ := wmms_dual_search I hI i δ ε hδ hε
    (fun k => (O k).isSome = true)
    (fun k hk => by
      apply hcomplete k
      have : WMMS I i ≤ I.w i * (L * (1 + δ) ^ k / I.w i) := by
        rw [mul_div_cancel₀ _ (ne_of_gt hwi)]; exact hk
      exact (wmms_le_iff_bin_packing I hI.1 i _).mp this)
    (fun k hk => by
      obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hk
      have hpack := hsound k B hB
      have := (wmms_le_iff_bin_packing I hI.1 i ((1 + ε) * (L * (1 + δ) ^ k / I.w i))).mpr
        ⟨B, hpack⟩
      calc WMMS I i ≤ I.w i * ((1 + ε) * (L * (1 + δ) ^ k / I.w i)) := this
        _ = (1 + ε) * (L * (1 + δ) ^ k) := by field_simp)
  refine ⟨k, hk, hacc, fun k' hk' => ?_, h1, h2⟩
  have := hmin k' hk'
  simpa using this
