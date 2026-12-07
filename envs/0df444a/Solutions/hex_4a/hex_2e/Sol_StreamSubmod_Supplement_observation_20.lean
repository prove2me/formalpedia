-- Prove2me | solution 1 for StreamSubmod.Supplement.observation_20
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T00:59:32.59861+00:00
-- url     : https://prove2.me/submissions/8068a7f7-b621-485c-826a-9f556d29c61b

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
/-- Observation 20 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.23): if
`‖x̂‖₁ < k`, then `x̂_e = p` for every `e ∈ supp(x̂)`. Otherwise, `‖x̂‖₁ = k`, and the first part
of the observation is still true for every element `e ∈ supp(x̂)` except for maybe a single
element.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : ℝ) (hc : 0 < c)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ) :
    let xh := alg3Run f k p c τ σ
    (l1 xh < (k : ℝ) → ∀ e ∈ supp xh, xh e = p) ∧
    (¬ l1 xh < (k : ℝ) → l1 xh = (k : ℝ) ∧ ∃ e₀ : E, ∀ e ∈ supp xh, e ≠ e₀ → xh e = p) := by
      intro xh
      let Inv : (E → ℝ) → Prop := fun x => l1 x ≤ (k : ℝ) ∧
        ∃ e₀ : Option E, ∀ i, (some i ≠ e₀ ∨ l1 x < (k : ℝ)) → x i = 0 ∨ x i = p
      have hl1 : ∀ (x : E → ℝ) (a : E) (m : ℝ),
          l1 (fun i => x i + m * ind {a} i) = l1 x + m := by
        intro x a m
        simp [l1, ind, Finset.sum_add_distrib]
      have step : ∀ (x : E → ℝ) (a : E), Inv x → x a = 0 → Inv (alg3Step f k p c τ x a) := by
        intro x a hI hxa
        obtain ⟨hle, e₀, he₀⟩ := hI
        unfold alg3Step
        split_ifs with hcond
        · rcases lt_or_eq_of_le hle with hlt | heq
          · refine ⟨?_, some a, ?_⟩
            · rw [hl1]; have := min_le_right p ((k:ℝ) - l1 x); linarith
            · intro i hi
              by_cases hia : i = a
              · subst hia
                rcases hi with hi | hi
                · exact absurd rfl hi
                · rw [hl1] at hi
                  right
                  simp only [ind, Finset.mem_singleton, if_true, hxa, mul_one, zero_add]
                  rcases min_choice p ((k:ℝ) - l1 x) with h | h
                  · exact h
                  · rw [h] at hi; linarith
              · simp only [ind, Finset.mem_singleton, hia, if_false, mul_zero, add_zero]
                exact he₀ i (Or.inr hlt)
          · have hm : min p ((k:ℝ) - l1 x) = 0 := by rw [heq, sub_self]; exact min_eq_right hp0.le
            have hx : (fun i => x i + min p ((k:ℝ) - l1 x) * ind {a} i) = x := by
              funext i; rw [hm]; ring
            rw [hx]; exact ⟨hle, e₀, he₀⟩
        · exact ⟨hle, e₀, he₀⟩
      have main : ∀ (L : List E) (x : E → ℝ), L.Nodup → (∀ i ∈ L, x i = 0) → Inv x →
          Inv (L.foldl (alg3Step f k p c τ) x) := by
        intro L
        induction L with
        | nil => intro x _ _ h; exact h
        | cons a L ih =>
          intro x hnd hz hI
          rw [List.foldl_cons]
          rw [List.nodup_cons] at hnd
          apply ih _ hnd.2
          · intro i hi
            have hia : i ≠ a := fun h => hnd.1 (h ▸ hi)
            unfold alg3Step
            split_ifs
            · simp only [ind, Finset.mem_singleton, hia, if_false, mul_zero, add_zero]
              exact hz i (List.mem_cons_of_mem a hi)
            · exact hz i (List.mem_cons_of_mem a hi)
          · exact step x a hI (hz a List.mem_cons_self)
      have h0 : Inv (fun _ => (0:ℝ)) := by
        refine ⟨?_, none, fun i _ => Or.inl rfl⟩
        simp [l1]
      have hfin := main σ _ hσ.1 (fun _ _ => rfl) h0
      change Inv xh at hfin
      obtain ⟨hle, e₀, he₀⟩ := hfin
      refine ⟨?_, ?_⟩
      · intro hlt e he
        have hpos : 0 < xh e := (Finset.mem_filter.mp he).2
        rcases he₀ e (Or.inr hlt) with h | h
        · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
        · exact h
      · intro hnlt
        have heq : l1 xh = (k:ℝ) := le_antisymm hle (not_lt.mp hnlt)
        refine ⟨heq, ?_⟩
        have hne : Nonempty E := by
          by_contra hE
          rw [not_nonempty_iff] at hE
          have : l1 xh = 0 := by simp [l1]
          have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
          linarith
        obtain ⟨d⟩ := hne
        refine ⟨e₀.getD d, ?_⟩
        intro e he hne'
        have hpos : 0 < xh e := (Finset.mem_filter.mp he).2
        have hsome : some e ≠ e₀ := by
          intro h; apply hne'; rw [← h]; rfl
        rcases he₀ e (Or.inl hsome) with h | h
        · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
        · exact h
