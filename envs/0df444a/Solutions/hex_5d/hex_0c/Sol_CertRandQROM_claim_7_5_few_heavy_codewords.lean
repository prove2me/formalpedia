-- Prove2me | solution 1 for CertRandQROM.claim_7_5_few_heavy_codewords
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:18:16.628697+00:00
-- url     : https://prove2.me/submissions/1730f01a-e5eb-471e-a52c-23f5cd8f7cee

import Mathlib
import Definitions.hex_84.hex_25.Def_CertRandQROM_code
import Definitions.hex_fd.hex_4c.Def_CertRandQROM_HeavilyQueries
import Definitions.hex_46.hex_2c.Def_TFNPRom_IsListRecoverable
import Theorems.hex_a3.hex_74.Thm_CertRandQROM_lemma_3_3_query_norms

open CertRandQROM
open Filter Asymptotics

private lemma asym' (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∀ᶠ l : ℕ in atTop, (2 : ℝ) ^ 18 * (l : ℝ) ^ K ≤ (2 : ℝ) ^ ((l : ℝ) ^ c / 12) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (isLittleO_log_rpow_atTop hc).bound
    (show 0 < Real.log 2 / (24 * ((K : ℝ) + 1)) by positivity)
  have h3 : ∀ᶠ x : ℝ in atTop, 18 * 24 ≤ x ^ c := (tendsto_rpow_atTop hc).eventually_ge_atTop _
  have h4 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hreal : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ 18 * x ^ K ≤ (2 : ℝ) ^ (x ^ c / 12) := by
    filter_upwards [h1, h3, h4] with x hx1 hx3 hx4
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx4
    have hxc : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le c
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hxc] at hx1
    rw [← Real.exp_log (by positivity : 0 < (2 : ℝ) ^ 18 * x ^ K),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hK : (K : ℝ) * Real.log x ≤ Real.log 2 / 24 * x ^ c := by
      have hKK : (K : ℝ) * (Real.log 2 / (24 * ((K : ℝ) + 1)) * x ^ c) ≤
          Real.log 2 / 24 * x ^ c := by
        have e : (K : ℝ) * (Real.log 2 / (24 * ((K : ℝ) + 1)) * x ^ c) =
            ((K : ℝ) / ((K : ℝ) + 1)) * (Real.log 2 / 24 * x ^ c) := by
          field_simp
        rw [e]
        have hfrac : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have hy : 0 ≤ Real.log 2 / 24 * x ^ c := by positivity
        nlinarith
      calc (K : ℝ) * Real.log x ≤ (K : ℝ) * (Real.log 2 / (24 * ((K : ℝ) + 1)) * x ^ c) := by
            gcongr
        _ ≤ _ := hKK
    have h18 : 18 * Real.log 2 ≤ Real.log 2 / 24 * x ^ c := by
      have := mul_le_mul_of_nonneg_left hx3 hl2.le
      nlinarith
    push_cast
    nlinarith
  exact tendsto_natCast_atTop_atTop.eventually hreal

private lemma nPar_eq' (F : ℕ → Type) [∀ l, Fintype (F l)] (l : ℕ)
    (hF : Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) :
    nPar F l = 2 ^ Nat.log 2 l - 1 := by
  unfold nPar NPar mPar
  rw [hF]
  have key : ∀ x : ℕ, 1 ≤ x → (x * x - 1) / (x + 1) = x - 1 := by
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have e2 : (y + 1) * (y + 1) = y * (y + 1 + 1) + 1 := by ring
    rw [e2, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
    omega
  have e : 2 ^ (2 * Nat.log 2 l) = 2 ^ Nat.log 2 l * 2 ^ Nat.log 2 l := by
    rw [← pow_add]
    ring_nf
  rw [e]
  exact key _ Nat.one_le_two_pow

open Classical in
/-- **Claim 7.5** (Coladangelo et al., arXiv:2608.31112 (sha256 b75095a2…), p.42), with the
definition of heavy querying just above it and the hypotheses of Lemma 7.4 (p.41): let
`c ∈ (0, 1/2)`, `t ∈ ℕ`, `α(λ) ≥ λ^{−t} 2^{−⌈λ^c/3⌉}`, `Q(λ) = 2^{o(λ^c)}` (with `Q ≥ 1`), and
let `L(λ)` be such that `C_λ` is `(1 − 1/(5√n), ⌈2^{λ^c}⌉, L(λ))`-list recoverable for large
`λ`. Then for sufficiently large `λ`, for every algorithm `A` making at most `Q(λ)` queries and
every oracle `h'`, the number of codewords `x ∈ C_λ` that `A^{h'}` heavily queries (at least
`√n/5` coordinates `i` with `w̃_{i,x_i}(h') ≥ α/(256 Q² n³)`) is at most `L(λ)`.

**Formalization Note** `Q = 2^{o(λ^c)}` is `∀ ε > 0`, eventually `Q(λ) ≤ 2^{ε λ^c}`. The
threshold `λ₀` is chosen before the algorithm. `L` is any function with the list-recovery
property (the paper's is Lemma 5.2's). `Q ≥ 1` is §3.2's standing assumption on the query
bound; it keeps `α/(256 Q² n³)` well defined. -/
theorem solution (F : ℕ → Type) [∀ l, Field (F l)] [∀ l, Fintype (F l)]
    [∀ l, DecidableEq (F l)] (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l))
    (γ : ∀ l, F l) (hγ : ∀ l, 2 ≤ l → orderOf (γ l) = Fintype.card (F l) - 1)
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1 / 2) (t : ℕ) (α : ℕ → ℝ)
    (hα : ∀ l : ℕ, ((l : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ ⌈(l : ℝ) ^ c / 3⌉₊)⁻¹ ≤ α l)
    (Q : ℕ → ℕ) (hQ₁ : ∀ l, 1 ≤ Q l)
    (hQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, (Q l : ℝ) ≤ (2 : ℝ) ^ (ε * (l : ℝ) ^ c))
    (L : ℕ → ℕ) (hL : ∃ l₁ : ℕ, ∀ l ≥ l₁, TFNPRom.IsListRecoverable (code F γ l)
      (1 - 1 / (5 * Real.sqrt (nPar F l))) ⌈(2 : ℝ) ^ ((l : ℝ) ^ c)⌉₊ (L l)) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (W : Type) [Fintype W] [DecidableEq W] (O : Type) [Fintype O]
      (Qa : ℕ), Qa ≤ Q l → ∀ (A : QueryAlg (Dom F l) W O Qa) (h' : Dom F l → Bool),
        ((code F γ l).filter fun x =>
          HeavilyQueries A h' x (α l / (256 * (Q l : ℝ) ^ 2 * (nPar F l : ℝ) ^ 3))).card ≤ L l  := by
  obtain ⟨l₁, hl₁⟩ := hL
  obtain ⟨l₂, hl₂⟩ := Filter.eventually_atTop.1 ((asym' c hc₀ (6 + 2 * t)).and (hQ (1 / 24) (by norm_num)))
  refine ⟨max (max l₁ l₂) 2, ?_⟩
  intro l hl W _ _ O _ Qa hQa A h'
  have hl1 : l₁ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have hl2' : l₂ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have hl2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  obtain ⟨hA, hQl⟩ := hl₂ l hl2'
  have hnval : nPar F l = 2 ^ Nat.log 2 l - 1 := nPar_eq' F l (hF l hl2)
  have hlog1 : 1 ≤ Nat.log 2 l := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    simpa using hl2
  have hn1 : 1 ≤ nPar F l := by
    rw [hnval]
    have : 2 ≤ 2 ^ Nat.log 2 l := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.log 2 l := Nat.pow_le_pow_right (by norm_num) hlog1
    omega
  have hnl : nPar F l ≤ l := by
    rw [hnval]
    have := Nat.pow_log_le_self 2 (show l ≠ 0 by omega)
    omega
  set n := nPar F l with hn
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnlR : (n : ℝ) ≤ l := by exact_mod_cast hnl
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  set X := (l : ℝ) ^ c with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by linarith) c
  have hαpos : 0 < α l := lt_of_lt_of_le (by positivity) (hα l)
  have hQ1 : (1 : ℝ) ≤ Q l := by exact_mod_cast hQ₁ l
  set η := α l / (256 * (Q l : ℝ) ^ 2 * (n : ℝ) ^ 3) with hη
  have hηpos : 0 < η := by positivity
  -- the number of heavy inputs is at most `2^{λ^c}`
  have hcount : (Qa : ℝ) ^ 2 / η ^ 2 ≤ (⌈(2 : ℝ) ^ X⌉₊ : ℝ) := by
    have hQaR : (Qa : ℝ) ≤ Q l := by exact_mod_cast hQa
    have hinvα : (α l)⁻¹ ≤ (l : ℝ) ^ t * (2 : ℝ) ^ ⌈X / 3⌉₊ := by
      have h := hα l
      rw [← mul_inv] at h
      have hpos : 0 < (l : ℝ) ^ t * (2 : ℝ) ^ ⌈X / 3⌉₊ := by positivity
      calc (α l)⁻¹ ≤ (((l : ℝ) ^ t * (2 : ℝ) ^ ⌈X / 3⌉₊)⁻¹)⁻¹ :=
            inv_anti₀ (by positivity) h
        _ = _ := inv_inv _
    have hceil : (2 : ℝ) ^ ⌈X / 3⌉₊ ≤ (2 : ℝ) ^ (X / 3 + 1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hQ6 : (Q l : ℝ) ^ 6 ≤ (2 : ℝ) ^ (X / 4) := by
      calc (Q l : ℝ) ^ 6 ≤ ((2 : ℝ) ^ (1 / 24 * X)) ^ 6 := by
            gcongr
        _ = (2 : ℝ) ^ (X / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1
            push_cast
            ring
    have hn6 : (n : ℝ) ^ 6 ≤ (l : ℝ) ^ 6 := by gcongr
    have e1 : (Q l : ℝ) ^ 2 / η ^ 2 = 256 ^ 2 * (Q l : ℝ) ^ 6 * (n : ℝ) ^ 6 * ((α l)⁻¹) ^ 2 := by
      rw [hη]
      field_simp
    calc (Qa : ℝ) ^ 2 / η ^ 2 ≤ (Q l : ℝ) ^ 2 / η ^ 2 := by
          gcongr
      _ = 256 ^ 2 * (Q l : ℝ) ^ 6 * (n : ℝ) ^ 6 * ((α l)⁻¹) ^ 2 := e1
      _ ≤ 256 ^ 2 * (2 : ℝ) ^ (X / 4) * (l : ℝ) ^ 6 *
            ((l : ℝ) ^ t * (2 : ℝ) ^ (X / 3 + 1)) ^ 2 := by
          gcongr
          exact le_trans hinvα (by gcongr)
      _ = (2 : ℝ) ^ 18 * (l : ℝ) ^ (6 + 2 * t) * ((2 : ℝ) ^ (X / 4) * ((2 : ℝ) ^ (X / 3)) ^ 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          ring
      _ = (2 : ℝ) ^ 18 * (l : ℝ) ^ (6 + 2 * t) * (2 : ℝ) ^ (11 * X / 12) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
      _ ≤ (2 : ℝ) ^ (X / 12) * (2 : ℝ) ^ (11 * X / 12) := by
          gcongr
      _ = (2 : ℝ) ^ X := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ (⌈(2 : ℝ) ^ X⌉₊ : ℝ) := Nat.le_ceil _
  -- the list-recovery sets
  set S : Fin n → Finset (Alph F l) :=
    fun i => Finset.univ.filter (fun σ => η ≤ totalQueryNorm A h' (i, σ)) with hS
  have hScard : ∀ i, (S i).card ≤ ⌈(2 : ℝ) ^ X⌉₊ := by
    intro i
    have h33 := (lemma_3_3_query_norms A h').2 η hηpos
    have hsub : (S i).card ≤ (Finset.univ.filter fun u => η ≤ totalQueryNorm A h' u).card := by
      apply Finset.card_le_card_of_injOn (fun σ => (i, σ))
      · intro σ hσ
        simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
        simpa using hσ
      · intro a _ b _ hab
        simpa using hab
    have : ((S i).card : ℝ) ≤ (⌈(2 : ℝ) ^ X⌉₊ : ℝ) :=
      le_trans (by exact_mod_cast hsub) (le_trans h33 hcount)
    exact_mod_cast this
  have hLR := hl₁ l hl1 S hScard
  refine le_trans (Finset.card_le_card ?_) hLR
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  obtain ⟨I₁, hI₁card, hI₁⟩ := hx.2
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hδ : (1 - (1 - 1 / (5 * Real.sqrt n))) * (n : ℝ) = Real.sqrt n / 5 := by
    have hnn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    rw [sub_sub_cancel]
    field_simp
    nlinarith [hnn]
  rw [hδ]
  calc Real.sqrt n / 5 ≤ I₁.card := hI₁card
    _ ≤ _ := by
      norm_cast
      apply Finset.card_le_card
      intro i hi
      simp [hS, hI₁ i hi]
