-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_6_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:31:17.57641+00:00
-- url     : https://prove2.me/submissions/1cebd67c-0786-44c8-a4ac-b9835ffb4612
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel
import Theorems.hex_7a.hex_0b.Thm_QAdviceGoodCodes_lemma_6_4
import Theorems.hex_97.hex_a3.Thm_QAdviceGoodCodes_lemma_6_6

set_option autoImplicit false

open QAdviceGoodCodes

/-- An explicit polynomial-versus-exponential bound: `A (n+1)^k ≤ exp(n/4)` for large `n`. -/
lemma c67_poly_le_exp (A k n : ℕ) (hn : A * 2 ^ k * 4 ^ (k + 1) * (k + 1).factorial + 1 ≤ n) :
    (A : ℝ) * ((n : ℝ) + 1) ^ k ≤ Real.exp ((n : ℝ) / 4) := by
  set C : ℕ := A * 2 ^ k * 4 ^ (k + 1) * (k + 1).factorial with hC
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 C) hn)
  have hCn : (C : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_succ C) hn)
  have h1 : ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2 : ((n : ℝ) / 4) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp ((n : ℝ) / 4) :=
    Real.pow_div_factorial_le_exp ((n : ℝ) / 4) (by positivity) (k + 1)
  have hf : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (A : ℝ) * (2 * (n : ℝ)) ^ k ≤ ((n : ℝ) / 4) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hf, div_pow, mul_pow, le_div_iff₀ (by positivity)]
    have hCR : (C : ℝ) = (A : ℝ) * 2 ^ k * 4 ^ (k + 1) * ((k + 1).factorial : ℝ) := by
      rw [hC]
      push_cast
      ring
    have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    calc (A : ℝ) * (2 ^ k * (n : ℝ) ^ k) * ((k + 1).factorial : ℝ) * 4 ^ (k + 1)
        = (C : ℝ) * (n : ℝ) ^ k := by rw [hCR]; ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hCn hnk
      _ = (n : ℝ) ^ (k + 1) := by ring
  calc (A : ℝ) * ((n : ℝ) + 1) ^ k ≤ (A : ℝ) * (2 * (n : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h3
    _ ≤ _ := h2

/-- `λ^5 < q(λ)`. -/
lemma c67_qOf_lt (lam : ℕ) : lam ^ 5 < qOf lam :=
  (Nat.find_spec (Nat.exists_infinite_primes (lam ^ 5 + 1))).1

/-- `q(λ) ≤ 2λ^5` for `λ ≥ 1` (Bertrand's postulate). -/
lemma c67_qOf_le (lam : ℕ) (hlam : 1 ≤ lam) : qOf lam ≤ 2 * lam ^ 5 := by
  obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (lam ^ 5) (pow_pos hlam 5).ne'
  exact le_trans (Nat.find_min' _ ⟨hr1, hr⟩) hr2

/-- `(1 − 1/λ^4)^{λ^5 ℓ/2} ≤ e^{−λℓ/2}`. -/
lemma c67_rpow_le_exp (lam ℓ : ℕ) (hlam : 1 ≤ lam) :
    (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) ≤
      Real.exp (-((lam : ℝ) * ℓ / 2)) := by
  have hl : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hl4 : (1 : ℝ) ≤ (lam : ℝ) ^ 4 := one_le_pow₀ hl
  have hy0 : 0 ≤ 1 - 1 / (lam : ℝ) ^ 4 := by
    have : 1 / (lam : ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hl4
    linarith
  have hy : 1 - 1 / (lam : ℝ) ^ 4 ≤ Real.exp (-(1 / (lam : ℝ) ^ 4)) := by
    have := Real.add_one_le_exp (-(1 / (lam : ℝ) ^ 4))
    linarith
  calc (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2)
      ≤ (Real.exp (-(1 / (lam : ℝ) ^ 4))) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) :=
        Real.rpow_le_rpow hy0 hy (by positivity)
    _ = Real.exp (-(1 / (lam : ℝ) ^ 4) * ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2)) :=
        (Real.exp_mul _ _).symm
    _ = Real.exp (-((lam : ℝ) * ℓ / 2)) := by
        congr 1
        have : (lam : ℝ) ≠ 0 := by linarith
        field_simp

/-- `exp(n/4) ≤ 2^{n/2}`. -/
lemma c67_exp_le_two_rpow (x : ℝ) (hx : 0 ≤ x) : Real.exp (x / 4) ≤ (2 : ℝ) ^ (x / 2) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have := Real.log_two_gt_d9
  nlinarith

/-- Monotonicity of the polynomial bounds `f n ≤ c (n+1)^c` in `c`. -/
lemma c67_poly_mono (f : ℕ → ℕ) (cf c : ℕ) (hcf : ∀ n, f n ≤ cf * (n + 1) ^ cf) (h : cf ≤ c) :
    ∀ n, f n ≤ c * (n + 1) ^ c := fun n =>
  le_trans (hcf n) (Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) h))

/-- The weights of `Bias_{n,p,Σ}` are nonnegative for `0 ≤ p ≤ 1`. -/
lemma c67_biasN_nonneg {ι Sg : Type} [Fintype ι] [Fintype Sg] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (G : ι → Sg → Bool) : 0 ≤ biasN p G := by
  unfold biasN biasW
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro a _
  split_ifs <;> linarith

/-- `Bias_{p,Σ}` is a probability distribution. -/
lemma c67_biasW_sum {Sg : Type} [Fintype Sg] [DecidableEq Sg] (p : ℝ) :
    ∑ g : Sg → Bool, biasW p g = 1 := by
  unfold biasW
  rw [← Fintype.prod_sum (fun (_ : Sg) (b : Bool) => if b then p else 1 - p)]
  simp

/-- `Bias_{n,p,Σ}` is a probability distribution. -/
lemma c67_biasN_sum {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (p : ℝ) : ∑ G : ι → Sg → Bool, biasN p G = 1 := by
  unfold biasN
  rw [← Fintype.prod_sum (fun (_ : ι) (g : Sg → Bool) => biasW p g)]
  simp [c67_biasW_sum]

open Classical in
/-- If `g ≥ 0` everywhere and `g ≥ β` off the event `P`, then `E[g] ≥ β (1 − Pr[P])`. -/
lemma c67_avg_lower {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : (ι → Sg → Bool) → Prop)
    (g : (ι → Sg → Bool) → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hg0 : ∀ G, 0 ≤ g G)
    (hg : ∀ G, ¬ P G → β ≤ g G) :
    β * (1 - biasPr p P) ≤ biasExp p g := by
  have hsum := c67_biasN_sum (ι := ι) (Sg := Sg) p
  have key : ∀ G : ι → Sg → Bool,
      β * biasN p G - β * (biasN p G * (if P G then (1 : ℝ) else 0)) ≤ biasN p G * g G := by
    intro G
    have hb := c67_biasN_nonneg p hp0 hp1 G
    by_cases hP : P G
    · rw [if_pos hP]
      nlinarith [hg0 G]
    · rw [if_neg hP]
      nlinarith [hg G hP]
  have hpr : biasPr p P = ∑ G, biasN p G * (if P G then (1 : ℝ) else 0) := by
    unfold biasPr biasExp
    rfl
  rw [hpr]
  unfold biasExp
  calc β * (1 - ∑ G, biasN p G * (if P G then (1 : ℝ) else 0))
      = ∑ G, (β * biasN p G - β * (biasN p G * (if P G then (1 : ℝ) else 0))) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
        ring
    _ ≤ ∑ G, biasN p G * g G := Finset.sum_le_sum (fun G _ => key G)


open Classical in
/-- If `g ≥ 0` everywhere and `g ≥ β` on the event `P`, then `E[g] ≥ β Pr[P]`. -/
lemma c67_avg_lower_pos {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : (ι → Sg → Bool) → Prop)
    (g : (ι → Sg → Bool) → ℝ) (β : ℝ) (hg0 : ∀ G, 0 ≤ g G) (hg : ∀ G, P G → β ≤ g G) :
    β * biasPr p P ≤ biasExp p g := by
  have hpr : biasPr p P = ∑ G, biasN p G * (if P G then (1 : ℝ) else 0) := by
    unfold biasPr biasExp
    rfl
  rw [hpr]
  unfold biasExp
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G _
  have hb := c67_biasN_nonneg p hp0 hp1 G
  by_cases hP : P G
  · rw [if_pos hP]
    nlinarith [hg G hP]
  · rw [if_neg hP]
    nlinarith [hg0 G]

/-- A query algorithm that makes no queries has an oracle-independent output distribution. -/
lemma c67_outProb_indep {X R I Aux Out : Type} [Fintype X] [Fintype R] [Fintype I] [Fintype Aux]
    [DecidableEq X] [DecidableEq R] [DecidableEq I] [DecidableEq Aux] [AddCommGroup R]
    (A : InputQueryAlg X R I Aux Out) (hT : A.alg.T = 0) (f g : X → R) (i : I) (P : Out → Prop) :
    A.outProb f i P = A.outProb g i P := by
  unfold InputQueryAlg.outProb
  rw [hT]
  rfl

theorem solution (Good : ∀ lam, Set (Hash lam))
    (hGood : ∀ᶠ lam in Filter.atTop,
      1 - ((2 : ℝ) ^ lam)⁻¹ ≤ hashPr (qOf lam) lam (· ∈ Good lam)) :
    ∀ a : ℝ, 0 < a → ∀ Q t : ℕ → ℕ,
      (∀ᶠ lam in Filter.atTop,
        (Q lam : ℝ) ≤ a * (lam : ℝ) ^ a ∧ (t lam : ℝ) ≤ a * (lam : ℝ) ^ a) →
      ∀ᶠ lam in Filter.atTop, ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
        (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin (t lam) → Bool) Aux Bool), A.alg.T = Q lam →
        ∃ Hs ∈ Good lam, ∃ Es : Set (Xc lam),
          (Es = Set.univ ∧
            ∀ w, A.outProb (toZ2 (cissOracle lam Hs Es)) w (· = true) < (2 : ℝ) / 3) ∨
          (∃ Fs : Set (Fin lam → Bool), Es ⊆ Fs ×ˢ Set.univ ∧ (Fs.ncard : ℝ) ≤ (2 : ℝ) ^ lam / 3 ∧
            (Es.ncard : ℝ) ≤ (2 : ℝ) ^ lam / 3 ∧
            ∃ w, (1 : ℝ) / 3 < A.outProb (toZ2 (cissOracle lam Hs Es)) w (· = true)) := by
  intro a ha Q t hQt
  obtain ⟨lam6, h66⟩ := QAdviceGoodCodes.lemma_6_6
  set k : ℕ := ⌈a⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr ha
  have hak : a ≤ (k : ℝ) := Nat.le_ceil a
  set L1 : ℕ := 576 * k ^ 2 * 2 ^ (2 * k) * 4 ^ (2 * k + 1) * (2 * k + 1).factorial + 1 with hL1def
  set L2 : ℕ := (k + 1) * 2 ^ k * 4 ^ (k + 1) * (k + 1).factorial + 1 with hL2def
  filter_upwards [hGood, hQt, Filter.eventually_ge_atTop (max (max lam6 4) (max L1 L2))]
    with lam hG hQtl hge
  intro Aux _ _ A hAT
  have hm1 : max lam6 4 ≤ lam := le_trans (le_max_left _ _) hge
  have hm2 : max L1 L2 ≤ lam := le_trans (le_max_right _ _) hge
  have hl6 : lam6 ≤ lam := le_trans (le_max_left _ _) hm1
  have hl4 : 4 ≤ lam := le_trans (le_max_right _ _) hm1
  have hL1 : L1 ≤ lam := le_trans (le_max_left _ _) hm2
  have hL2 : L2 ≤ lam := le_trans (le_max_right _ _) hm2
  have hlam1 : 1 ≤ lam := by omega
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
  by_contra hcon
  -- if no instance is misclassified, `A` decides CISS on `Good lam`
  have hYes : ∀ H ∈ Good lam, ∃ w,
      (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true) := by
    intro H hH
    by_contra hno
    push Not at hno
    exact hcon ⟨H, hH, Set.univ, Or.inl ⟨rfl, hno⟩⟩
  have hNo : ∀ H ∈ Good lam, ∀ E : Set (Xc lam), (E.ncard : ℝ) ≤ (2 : ℝ) ^ lam / 3 → ∀ w,
      A.outProb (toZ2 (cissOracle lam H E)) w (· = true) ≤ (1 : ℝ) / 3 := by
    intro H hH E hE w
    by_contra hno
    push Not at hno
    apply hcon
    refine ⟨H, hH, E, Or.inr ⟨Prod.fst '' E, ?_, ?_, hE, w, hno⟩⟩
    · intro y hy
      exact ⟨⟨y, hy, rfl⟩, Set.mem_univ _⟩
    · have h1 : (Prod.fst '' E).ncard ≤ E.ncard := Set.ncard_image_le (Set.toFinite E)
      calc ((Prod.fst '' E).ncard : ℝ) ≤ E.ncard := by exact_mod_cast h1
        _ ≤ _ := hE
  -- `Good lam` is nonempty
  have htwo : ((2 : ℝ) ^ lam)⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ lam := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ lam := pow_le_pow_right₀ (by norm_num) hlam1
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hne : ∃ H, H ∈ Good lam := by
    by_contra hemp
    push Not at hemp
    have h0 : hashPr (qOf lam) lam (· ∈ Good lam) = 0 := by
      unfold hashPr biasPr biasExp
      apply Finset.sum_eq_zero
      intro H _
      simp [hemp H]
    rw [h0] at hG
    linarith
  obtain ⟨H1, hH1⟩ := hne
  rcases Nat.eq_zero_or_pos A.alg.T with hT0 | hT1
  · -- no queries: the YES and NO instances have the same acceptance probability
    obtain ⟨w, hw⟩ := hYes H1 hH1
    have h2 := hNo H1 hH1 ∅ (by rw [Set.ncard_empty, Nat.cast_zero]; positivity) w
    rw [c67_outProb_indep A hT0 (toZ2 (cissOracle lam H1 Set.univ))
      (toZ2 (cissOracle lam H1 ∅))] at hw
    linarith
  · have hDec : DecidesCISS (Good lam) A := ⟨hYes, hNo⟩
    have hQpos : 0 < Q lam := by
      rw [← hAT]
      exact hT1
    have hQ1 : (1 : ℝ) ≤ (Q lam : ℝ) := by exact_mod_cast hQpos
    have hQne : (Q lam : ℝ) ≠ 0 := by linarith
    have hpowk : (lam : ℝ) ^ a ≤ ((lam : ℝ) + 1) ^ k := by
      calc (lam : ℝ) ^ a ≤ (lam : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hlamR hak
        _ = (lam : ℝ) ^ k := Real.rpow_natCast _ _
        _ ≤ ((lam : ℝ) + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    have hQR : (Q lam : ℝ) ≤ (k : ℝ) * ((lam : ℝ) + 1) ^ k :=
      le_trans hQtl.1 (mul_le_mul hak hpowk (by positivity) (by positivity))
    have htR : (t lam : ℝ) ≤ (k : ℝ) * ((lam : ℝ) + 1) ^ k :=
      le_trans hQtl.2 (mul_le_mul hak hpowk (by positivity) (by positivity))
    set ℓ : ℕ := t lam + lam with hℓdef
    have hA := c67_poly_le_exp (k + 1) k lam hL2
    have hℓexp : (ℓ : ℝ) ≤ Real.exp ((lam : ℝ) / 4) := by
      have h1 : (lam : ℝ) ≤ ((lam : ℝ) + 1) ^ k := by
        have : (lam : ℝ) + 1 ≤ ((lam : ℝ) + 1) ^ k := le_self_pow₀ (by linarith) (by omega)
        linarith
      have hℓR : (ℓ : ℝ) = (t lam : ℝ) + lam := by
        rw [hℓdef]
        push_cast
        ring
      rw [hℓR]
      calc (t lam : ℝ) + lam ≤ (k : ℝ) * ((lam : ℝ) + 1) ^ k + ((lam : ℝ) + 1) ^ k := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * ((lam : ℝ) + 1) ^ k := by push_cast; ring
        _ ≤ _ := hA
    have hX2 : (ℓ : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) / 2) :=
      le_trans hℓexp (c67_exp_le_two_rpow _ (by positivity))
    have hsq : (2 : ℝ) ^ ((lam : ℝ) / 2) * (2 : ℝ) ^ ((lam : ℝ) / 2) = (2 : ℝ) ^ lam := by
      rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) / 2) := by
      have hl4R : (4 : ℝ) ≤ lam := by exact_mod_cast hl4
      have : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      norm_num at this
      linarith
    have hℓ3 : (ℓ : ℝ) ≤ (2 : ℝ) ^ lam / 3 := by
      rw [← hsq]
      nlinarith [hX2, h4]
    have hℓ2' : (ℓ : ℝ) ≤ (2 : ℝ) ^ lam := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ lam := by positivity
      linarith
    -- Lemma 6.4: a query-free guesser succeeding on every `H ∈ Good`
    obtain ⟨D, hD, hDb⟩ := QAdviceGoodCodes.lemma_6_4 (Good lam) A hT1 hDec ℓ hℓ3
    rw [hAT] at hDb
    -- Lemma 6.6: no query-free guesser succeeds with large probability
    have h66' := h66 lam hl6 (qOf lam) (c67_qOf_lt lam) (c67_qOf_le lam hlam1) ℓ hℓ2' D hD
    set β : ℝ := ((2 : ℝ) ^ (t lam))⁻¹ * (1 / (144 * (Q lam : ℝ) ^ 2)) ^ ℓ with hβ
    have hβ0 : 0 < β :=
      mul_pos (inv_pos.mpr (by positivity)) (pow_pos (div_pos one_pos (by positivity)) _)
    have hg0 : ∀ H, 0 ≤ guessSuccQ (qOf lam) lam D H := by
      intro H
      unfold guessSuccQ
      apply Finset.sum_nonneg
      intro T _
      split_ifs
      · exact hD.1 T
      · exact le_refl 0
    have hp4_0 : (0 : ℝ) ≤ 1 / (lam : ℝ) ^ 4 := by positivity
    have hp4_1 : 1 / (lam : ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hlamR
    have hlow := c67_avg_lower_pos (1 / (lam : ℝ) ^ 4) hp4_0 hp4_1 (· ∈ Good lam)
      (guessSuccQ (qOf lam) lam D) β hg0 (fun H hH => hDb H hH)
    unfold hashPr at hG
    unfold hashExp at h66'
    have hup := c67_rpow_le_exp lam ℓ hlam1
    have hchain : β * (1 / 2) ≤ Real.exp (-((lam : ℝ) * ℓ / 2)) := by
      calc β * (1 / 2) ≤ β * (1 - ((2 : ℝ) ^ lam)⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ hβ0.le
            linarith
        _ ≤ β * biasPr (1 / (lam : ℝ) ^ 4) (· ∈ Good lam) := mul_le_mul_of_nonneg_left hG hβ0.le
        _ ≤ biasExp (1 / (lam : ℝ) ^ 4) (guessSuccQ (qOf lam) lam D) := hlow
        _ ≤ _ := h66'
        _ ≤ _ := hup
    have hK : 576 * (Q lam : ℝ) ^ 2 < Real.exp ((lam : ℝ) / 2) := by
      have hB' := c67_poly_le_exp (576 * k ^ 2) (2 * k) lam hL1
      have e2 : (Q lam : ℝ) ^ 2 ≤ ((k : ℝ) * ((lam : ℝ) + 1) ^ k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hQR 2
      calc 576 * (Q lam : ℝ) ^ 2 ≤ 576 * ((k : ℝ) * ((lam : ℝ) + 1) ^ k) ^ 2 := by linarith
        _ = ((576 * k ^ 2 : ℕ) : ℝ) * ((lam : ℝ) + 1) ^ (2 * k) := by push_cast; ring
        _ ≤ Real.exp ((lam : ℝ) / 4) := hB'
        _ < Real.exp ((lam : ℝ) / 2) := Real.exp_lt_exp.mpr (by linarith)
    have hℓ1 : 1 ≤ ℓ := by omega
    have htℓ : t lam ≤ ℓ := by omega
    have hX : 2 * (2 : ℝ) ^ (t lam) * (144 * (Q lam : ℝ) ^ 2) ^ ℓ <
        Real.exp ((lam : ℝ) * ℓ / 2) := by
      calc 2 * (2 : ℝ) ^ (t lam) * (144 * (Q lam : ℝ) ^ 2) ^ ℓ
          ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ * (144 * (Q lam : ℝ) ^ 2) ^ ℓ := by
            gcongr
            all_goals first
              | exact le_self_pow₀ (by norm_num) (by omega)
              | exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) htℓ
              | exact htℓ
              | norm_num
        _ = (576 * (Q lam : ℝ) ^ 2) ^ ℓ := by
            rw [← mul_pow, ← mul_pow]
            ring
        _ < (Real.exp ((lam : ℝ) / 2)) ^ ℓ := pow_lt_pow_left₀ hK (by positivity) (by omega)
        _ = Real.exp ((lam : ℝ) * ℓ / 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    have hXpos : 0 < 2 * (2 : ℝ) ^ (t lam) * (144 * (Q lam : ℝ) ^ 2) ^ ℓ := by positivity
    have hβeq : β * (1 / 2) = 1 / (2 * (2 : ℝ) ^ (t lam) * (144 * (Q lam : ℝ) ^ 2) ^ ℓ) := by
      rw [hβ, one_div_pow]
      field_simp
    have hrev : Real.exp (-((lam : ℝ) * ℓ / 2)) < β * (1 / 2) := by
      rw [hβeq, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt hXpos hX
    linarith
