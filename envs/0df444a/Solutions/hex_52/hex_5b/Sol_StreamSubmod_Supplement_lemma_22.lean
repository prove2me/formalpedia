-- Prove2me | solution 1 for StreamSubmod.Supplement.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T00:59:50.984508+00:00
-- url     : https://prove2.me/submissions/5d9b5066-746c-4dbf-9e42-1556a508a6e8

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
/-- Lemma 22 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.23): if `‖x̂‖₁ = k`, then
`F(x̂) ≥ cτ`.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : ℝ) (hc : 0 < c)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ) :
    let xh := alg3Run f k p c τ σ
    l1 xh = (k : ℝ) → c * τ ≤ F f xh := by
      intro xh hl1
      have key : ∀ (x : E → ℝ) (e : E) (t : ℝ), F f (Function.update x e t)
          = t * F f (Function.update x e 1) + (1 - t) * F f (Function.update x e 0) := by
        intro x e t
        unfold F
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Fintype.prod_eq_mul_prod_compl e, Fintype.prod_eq_mul_prod_compl e,
          Fintype.prod_eq_mul_prod_compl e]
        have hc : ∀ s : ℝ, ∏ i ∈ ({e}ᶜ : Finset E), (if i ∈ S then Function.update x e s i
            else 1 - Function.update x e s i)
            = ∏ i ∈ ({e}ᶜ : Finset E), (if i ∈ S then x i else 1 - x i) := by
          intro s
          refine Finset.prod_congr rfl fun i hi => ?_
          have : i ≠ e := by simpa using hi
          simp [Function.update_of_ne this]
        rw [hc, hc, hc]
        simp only [Function.update_self]
        split_ifs <;> ring
      have hpd : ∀ (x : E → ℝ) (e : E), (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
          partialDeriv f x e = F f (Function.update x e 1) - F f (Function.update x e 0) := by
        intro x e hx
        unfold partialDeriv
        congr 2
        · funext i
          by_cases h : i = e
          · subst h; simp [ind, (hx i).2]
          · simp [ind, h, Function.update_of_ne h, (hx i).1]
        · funext i
          by_cases h : i = e
          · subst h; simp [ind, (hx i).1]
          · simp [ind, h, Function.update_of_ne h, (hx i).2]
      have hstep : ∀ (x : E → ℝ) (e : E) (δ : ℝ), F f (fun i => x i + δ * ind {e} i)
          = F f x + δ * (F f (Function.update x e 1) - F f (Function.update x e 0)) := by
        intro x e δ
        have h1 : (fun i => x i + δ * ind {e} i) = Function.update x e (x e + δ) := by
          funext i
          by_cases h : i = e
          · subst h; simp [ind]
          · simp [ind, h, Function.update_of_ne h]
        have h2 : x = Function.update x e (x e) := by simp
        rw [h1, key]
        conv_rhs => rw [h2, key, ← h2]

        ring
      have hl1step : ∀ (x : E → ℝ) (e : E) (δ : ℝ), l1 (fun i => x i + δ * ind {e} i) = l1 x + δ := by
        intro x e δ
        unfold l1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [ind]
      have inv : ∀ L : List E, L.Nodup → ∀ x : E → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
          (∀ i ∈ L, x i = 0) → l1 x ≤ k →
          F f x - c * τ / k * l1 x ≤ F f (L.foldl (alg3Step f k p c τ) x)
            - c * τ / k * l1 (L.foldl (alg3Step f k p c τ) x) := by
        intro L
        induction L with
        | nil => intro _ x _ _ _; simp
        | cons a L ih =>
          intro hnd x hx h0 hl
          rw [List.nodup_cons] at hnd
          rw [List.foldl_cons]
          unfold alg3Step
          split_ifs with h
          · set δ := min p ((k : ℝ) - l1 x) with hδ
            have hδ0 : 0 ≤ δ := le_min hp0.le (sub_nonneg.2 hl)
            have hδp : δ ≤ p := min_le_left _ _
            have hδk : δ ≤ (k : ℝ) - l1 x := min_le_right _ _
            have hxa : x a = 0 := h0 a (by simp)
            refine le_trans ?_ (ih hnd.2 _ ?_ ?_ ?_)
            · rw [hstep, hl1step]
              rw [hpd x a hx] at h
              have := mul_le_mul_of_nonneg_left h hδ0
              nlinarith
            · intro i
              by_cases hi : i = a
              · subst hi; simp [ind, hxa]; constructor <;> linarith
              · simp [ind, hi, hx i]
            · intro i hi
              have : i ≠ a := fun h' => hnd.1 (h' ▸ hi)
              simp [ind, this, h0 i (by simp [hi])]
            · rw [hl1step]; linarith
          · exact ih hnd.2 x hx (fun i hi => h0 i (by simp [hi])) hl
      have hmain := inv σ hσ.1 (fun _ => 0) (fun i => by simp) (fun i _ => rfl) (by simp [l1])
      have hF0 : 0 ≤ F f (fun _ => 0) := by
        unfold F
        refine Finset.sum_nonneg fun S _ => mul_nonneg (hf0 S) (Finset.prod_nonneg fun i _ => ?_)
        split_ifs <;> norm_num
      have hl0 : l1 (fun _ : E => (0:ℝ)) = 0 := by simp [l1]
      change F f (fun _ => 0) - c * τ / k * l1 (fun _ : E => (0:ℝ)) ≤ F f xh - c * τ / k * l1 xh at hmain
      rw [hl0, hl1] at hmain
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hk0] at hmain
      linarith
