-- Prove2me | solution 1 for StreamSubmod.Supplement.observation_21
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T00:59:41.661959+00:00
-- url     : https://prove2.me/submissions/5093a91c-a10f-412c-a436-eb91780a6a67

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Observation 21 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.23): Algorithm 3 can
be implemented so that it stores at most `O(k/p)` elements. By the proof (p.23), it needs to store
only the elements of `supp(x)`.

**Formalization Note.** The stored elements after a prefix `L` of the stream are those of
`supp(x)` for the current fractional solution `x = alg3Run f k p c τ L`; the empty prefix is
included. The constant `C` of `O(·)` is universal: it is chosen before the ground set, `f`, `k`,
`p`, `c` and `τ`. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Finset E → ℝ), (∀ S, 0 ≤ f S) →
      Submodular f →
      ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ, 0 < p → p < 1 → ∀ c : ℝ, 0 < c →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ optVal f k →
      ∀ σ : List E, IsStream σ →
      ∀ L, L <+: σ → ((supp (alg3Run f k p c τ L)).card : ℝ) ≤ C * (k : ℝ) / p := by
        refine ⟨2, by norm_num, ?_⟩
        intro E _ _ f _ _ k hk p hp hp1 c _ τ _ _ σ _ L _
        have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
        let P : (E → ℝ) → Prop := fun x => l1 x ≤ k ∧ ((supp x).card : ℝ) * p ≤ l1 x + p ∧
          (l1 x < k → ((supp x).card : ℝ) * p ≤ l1 x)
        have step : ∀ x e, P x → P (alg3Step f k p c τ x e) := by
          intro x e ⟨h1, h2, h3⟩
          unfold alg3Step
          split_ifs with hc
          swap
          · exact ⟨h1, h2, h3⟩
          · set δ := min p ((k:ℝ) - l1 x) with hδ
            have hδp : δ ≤ p := min_le_left _ _
            have hδk : δ ≤ (k:ℝ) - l1 x := min_le_right _ _
            have hδ0 : 0 ≤ δ := le_min hp.le (by linarith)
            have hl1 : l1 (fun i => x i + δ * ind {e} i) = l1 x + δ := by
              unfold l1
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp [ind]
            rcases hδ0.eq_or_lt with h0 | h0
            · have : (fun i => x i + δ * ind {e} i) = x := by
                funext i; rw [← h0]; ring
              rw [this]; exact ⟨h1, h2, h3⟩
            · have hsub : supp (fun i => x i + δ * ind {e} i) ⊆ insert e (supp x) := by
                intro i hi
                simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
                by_cases hie : i = e
                · exact Or.inl hie
                · right; simpa [ind, hie] using hi
              have hcard : ((supp (fun i => x i + δ * ind {e} i)).card : ℝ) ≤ (supp x).card + 1 := by
                have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                exact_mod_cast this
              have hlt : l1 x < k := by linarith
              have h3' := h3 hlt
              show _ ∧ _ ∧ _
              rw [hl1]
              refine ⟨by linarith, by nlinarith, ?_⟩
              intro hlt2
              have : δ = p := by
                rcases min_cases p ((k:ℝ) - l1 x) with h | h
                · rw [hδ]; exact h.1
                · exfalso; rw [hδ, h.1] at hlt2; linarith
              nlinarith [mul_le_mul_of_nonneg_right hcard hp.le]
        have hall : ∀ (L : List E) x, P x → P (L.foldl (alg3Step f k p c τ) x) := by
          intro L
          induction L with
          | nil => intro x hx; exact hx
          | cons a t ih => intro x hx; exact ih _ (step x a hx)
        have h0 : P (fun _ => 0) := by
          have hs : supp (E := E) (fun _ => 0) = ∅ := by simp [supp]
          have hl : l1 (E := E) (fun _ => 0) = 0 := by simp [l1]
          refine ⟨?_, ?_, ?_⟩ <;> simp only [hs, hl] <;> intros <;> simp <;> linarith
        obtain ⟨h1, h2, _⟩ := hall L _ h0
        show ((supp (L.foldl (alg3Step f k p c τ) (fun _ => 0))).card : ℝ) ≤ 2 * (k:ℝ) / p
        rw [le_div_iff₀ hp]
        nlinarith
