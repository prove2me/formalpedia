-- Prove2me | solution 1 for FTInterfacesQLDPC.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:30:05.002243+00:00
-- url     : https://prove2.me/submissions/5890d75a-5471-48e5-8ae2-a652ad828b81

import Mathlib
import Definitions.hex_79.hex_46.Def_FTInterfacesQLDPC_Channels

open FTInterfacesQLDPC
open scoped Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

lemma l18_block_card {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    (Finset.univ.filter (fun q : (Σ j : Fin h, Fin (n j)) => q.1 = i)).card = n i := by
  have : (Finset.univ.filter (fun q : (Σ j : Fin h, Fin (n j)) => q.1 = i)) =
      (Finset.univ : Finset (Fin (n i))).map
        (Function.Embedding.sigmaMk (β := fun j => Fin (n j)) i) := by
    ext ⟨j, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩
      exact ((Sigma.mk.inj hy).1).symm
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Tail bound: the sets containing at least `k` points with property `p`. -/
lemma l18_tail {Q : Type} [Fintype Q] [DecidableEq Q] (P : Finset Q → ℝ) (hP0 : ∀ A, 0 ≤ P A)
    (p : Q → Prop) [DecidablePred p] (d : ℝ)
    (hP : ∀ T : Finset Q, (∀ q ∈ T, p q) → ∑ A ∈ Finset.univ.filter (fun A => T ⊆ A), P A ≤ d ^ T.card)
    (k : ℕ) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset Q => k ≤ (A.filter p).card), P A ≤
      ((Finset.univ.filter p).card.choose k : ℝ) * d ^ k := by
  classical
  set B := Finset.univ.filter p with hB
  have hnn : ∀ A : Finset Q, ∀ T : Finset Q, 0 ≤ (if T ⊆ A then P A else 0) := by
    intro A T
    split_ifs
    · exact hP0 A
    · exact le_rfl
  calc ∑ A ∈ Finset.univ.filter (fun A : Finset Q => k ≤ (A.filter p).card), P A
      ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset Q => k ≤ (A.filter p).card),
          ∑ T ∈ B.powersetCard k, (if T ⊆ A then P A else 0) := by
        apply Finset.sum_le_sum
        intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨T0, hT0, hT0c⟩ := Finset.exists_subset_card_eq hA.2
        have hT0B : T0 ⊆ B := by
          intro q hq
          have := hT0 hq
          rw [Finset.mem_filter] at this
          rw [hB, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, this.2⟩
        have hT0A : T0 ⊆ A := fun q hq => (Finset.mem_filter.mp (hT0 hq)).1
        have hT0mem : T0 ∈ B.powersetCard k := Finset.mem_powersetCard.mpr ⟨hT0B, hT0c⟩
        calc P A = (if T0 ⊆ A then P A else 0) := by rw [if_pos hT0A]
          _ ≤ ∑ T ∈ B.powersetCard k, (if T ⊆ A then P A else 0) :=
            Finset.single_le_sum (fun T _ => hnn A T) hT0mem
    _ ≤ ∑ A, ∑ T ∈ B.powersetCard k, (if T ⊆ A then P A else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro A _ _
        exact Finset.sum_nonneg (fun T _ => hnn A T)
    _ = ∑ T ∈ B.powersetCard k, ∑ A, (if T ⊆ A then P A else 0) := Finset.sum_comm
    _ = ∑ T ∈ B.powersetCard k, ∑ A ∈ Finset.univ.filter (fun A => T ⊆ A), P A := by
        apply Finset.sum_congr rfl
        intro T _
        rw [Finset.sum_filter]
    _ ≤ ∑ T ∈ B.powersetCard k, d ^ k := by
        apply Finset.sum_le_sum
        intro T hT
        rw [Finset.mem_powersetCard] at hT
        rw [← hT.2]
        apply hP T
        intro q hq
        have := hT.1 hq
        rw [hB, Finset.mem_filter] at this
        exact this.2
    _ = (B.card.choose k : ℝ) * d ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Union bound for sums of nonnegative weights. -/
lemma l18_union {Q ι : Type} [Fintype Q] [Fintype ι] (P : Finset Q → ℝ) (hP0 : ∀ A, 0 ≤ P A)
    (E : ι → Finset Q → Prop) [∀ i, DecidablePred (E i)] [DecidablePred (fun A => ∃ i, E i A)] :
    ∑ A ∈ Finset.univ.filter (fun A => ∃ i, E i A), P A ≤
      ∑ i, ∑ A ∈ Finset.univ.filter (E i), P A := by
  classical
  have hnn : ∀ A i, 0 ≤ (if E i A then P A else 0) := by
    intro A i
    split_ifs
    · exact hP0 A
    · exact le_rfl
  calc ∑ A ∈ Finset.univ.filter (fun A => ∃ i, E i A), P A
      ≤ ∑ A ∈ Finset.univ.filter (fun A => ∃ i, E i A), ∑ i, (if E i A then P A else 0) := by
        apply Finset.sum_le_sum
        intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨i0, hi0⟩ := hA.2
        calc P A = (if E i0 A then P A else 0) := by rw [if_pos hi0]
          _ ≤ ∑ i, (if E i A then P A else 0) :=
            Finset.single_le_sum (fun i _ => hnn A i) (Finset.mem_univ i0)
    _ ≤ ∑ A, ∑ i, (if E i A then P A else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro A _ _
        exact Finset.sum_nonneg (fun i _ => hnn A i)
    _ = ∑ i, ∑ A, (if E i A then P A else 0) := Finset.sum_comm
    _ = ∑ i, ∑ A ∈ Finset.univ.filter (E i), P A := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter]

lemma l18_binom_term (μ : ℝ) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (n k : ℕ) (hkn : k ≤ n) :
    (n.choose k : ℝ) * μ ^ k * (1 - μ) ^ (n - k) ≤ 1 := by
  have h := add_pow μ (1 - μ) n
  rw [add_sub_cancel, one_pow] at h
  have hk : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 0 ≤ 1 - μ := by linarith
  have := Finset.single_le_sum (f := fun j => μ ^ j * (1 - μ) ^ (n - j) * (n.choose j : ℝ))
    (fun j _ => by positivity) hk
  calc (n.choose k : ℝ) * μ ^ k * (1 - μ) ^ (n - k)
      = μ ^ k * (1 - μ) ^ (n - k) * (n.choose k : ℝ) := by ring
    _ ≤ _ := this
    _ = 1 := h.symm

lemma l18_numeric (μ δ : ℝ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ < (2 : ℝ) ^ (-(h2 μ / μ))) (n k : ℕ) (hk : μ * n < k) :
    (n.choose k : ℝ) * δ ^ k ≤ ((2 : ℝ) ^ (h2 μ / μ) * δ) ^ (μ * n) := by
  have hRnn : 0 ≤ ((2 : ℝ) ^ (h2 μ / μ) * δ) ^ (μ * n) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hδ0) _
  by_cases hkn : n < k
  · rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, zero_mul]
    exact hRnn
  push Not at hkn
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  rcases eq_or_lt_of_le hδ0 with hδz | hδpos
  · have h0 : δ ^ k = 0 := by rw [← hδz, zero_pow hkpos.ne']
    rw [h0, mul_zero]
    exact hRnn
  -- logarithmic comparison
  have hlog2 : Real.log 2 ≠ 0 := by positivity
  have h1μ : 0 < 1 - μ := by linarith
  have hbin : Real.binEntropy μ = -(μ * Real.log μ) - (1 - μ) * Real.log (1 - μ) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    ring
  -- `log δ ≤ log μ - log (1 - μ)`
  have hlogδ : Real.log δ ≤ Real.log μ - Real.log (1 - μ) := by
    have h1 : Real.log δ < Real.log ((2 : ℝ) ^ (-(h2 μ / μ))) := Real.log_lt_log hδpos hδ
    rw [Real.log_rpow (by norm_num)] at h1
    have h2' : -(h2 μ / μ) * Real.log 2 = Real.log μ + (1 - μ) / μ * Real.log (1 - μ) := by
      unfold h2
      rw [hbin]
      field_simp
      ring
    rw [h2'] at h1
    have hl1 : Real.log (1 - μ) < 0 := Real.log_neg h1μ (by linarith)
    have : (1 - μ) / μ * Real.log (1 - μ) ≤ - Real.log (1 - μ) := by
      have e : (1 - μ) / μ * Real.log (1 - μ) + Real.log (1 - μ) = Real.log (1 - μ) / μ := by
        field_simp
        ring
      have : Real.log (1 - μ) / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hl1.le hμ₀.le
      linarith
    linarith
  -- the right-hand side as an exponential
  have hR : ((2 : ℝ) ^ (h2 μ / μ) * δ) ^ (μ * n) =
      Real.exp (n * Real.binEntropy μ + μ * n * Real.log δ) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) hδpos.ne',
      Real.log_rpow (by norm_num)]
    congr 1
    unfold h2
    field_simp
  -- the left-hand side is at most an exponential
  have hpos : 0 < μ ^ k * (1 - μ) ^ (n - k) := by positivity
  have hC : (n.choose k : ℝ) ≤ 1 / (μ ^ k * (1 - μ) ^ (n - k)) := by
    rw [le_div_iff₀ hpos]
    have := l18_binom_term μ hμ₀.le hμ₁.le n k hkn
    linarith [show (n.choose k : ℝ) * (μ ^ k * (1 - μ) ^ (n - k)) =
      (n.choose k : ℝ) * μ ^ k * (1 - μ) ^ (n - k) by ring]
  have hL : 1 / (μ ^ k * (1 - μ) ^ (n - k)) * δ ^ k =
      Real.exp (k * Real.log δ - k * Real.log μ - (n - k : ℝ) * Real.log (1 - μ)) := by
    have hpos2 : 0 < 1 / (μ ^ k * (1 - μ) ^ (n - k)) * δ ^ k := by positivity
    rw [← Real.exp_log hpos2]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) hpos.ne',
      Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Nat.cast_sub hkn]
    ring
  calc (n.choose k : ℝ) * δ ^ k ≤ 1 / (μ ^ k * (1 - μ) ^ (n - k)) * δ ^ k :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = Real.exp (k * Real.log δ - k * Real.log μ - (n - k : ℝ) * Real.log (1 - μ)) := hL
    _ ≤ Real.exp (n * Real.binEntropy μ + μ * n * Real.log δ) := by
        apply Real.exp_le_exp.mpr
        rw [hbin]
        have hk' : 0 ≤ (k : ℝ) - μ * n := by linarith
        have := mul_nonneg hk' (sub_nonneg.mpr hlogδ)
        nlinarith [this]
    _ = _ := hR.symm

lemma l18_bad_bound {h : ℕ} (hh : 0 < h) (n : Fin h → ℕ) (μ δ : ℝ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < (2 : ℝ) ^ (-(h2 μ / μ)))
    (P : Finset (Σ i : Fin h, Fin (n i)) → ℝ) (hP0 : ∀ A, 0 ≤ P A)
    (hP : ∀ (i : Fin h) (T : Finset (Σ i : Fin h, Fin (n i))), (∀ q ∈ T, q.1 = i) →
      ∑ A ∈ Finset.univ.filter (fun A => T ⊆ A), P A ≤ δ ^ T.card) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
        ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)), P A ≤
      h * ((2 : ℝ) ^ (h2 μ / μ) * δ) ^ (μ * (Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n : ℕ)) := by
  classical
  set b := (2 : ℝ) ^ (h2 μ / μ) * δ with hbdef
  have hb0 : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hδ0
  have hb1 : b ≤ 1 := by
    have h2pos : 0 < (2 : ℝ) ^ (h2 μ / μ) := Real.rpow_pos_of_pos (by norm_num) _
    have : (2 : ℝ) ^ (h2 μ / μ) * (2 : ℝ) ^ (-(h2 μ / μ)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc b = (2 : ℝ) ^ (h2 μ / μ) * δ := rfl
      _ ≤ (2 : ℝ) ^ (h2 μ / μ) * (2 : ℝ) ^ (-(h2 μ / μ)) :=
          mul_le_mul_of_nonneg_left hδ.le h2pos.le
      _ = 1 := this
  set nmin := Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n with hnmin
  calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
          ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)), P A
      ≤ ∑ i, ∑ A ∈ Finset.univ.filter (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
          μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)), P A :=
        l18_union P hP0 (fun i A => μ * n i < ((A.filter fun q => q.1 = i).card : ℝ))
    _ = ∑ i, ∑ A ∈ Finset.univ.filter (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
          ⌊μ * n i⌋₊ + 1 ≤ (A.filter fun q => q.1 = i).card), P A := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Nat.floor_lt (by positivity), Nat.lt_iff_add_one_le]
    _ ≤ ∑ i, ((n i).choose (⌊μ * n i⌋₊ + 1) : ℝ) * δ ^ (⌊μ * n i⌋₊ + 1) := by
        apply Finset.sum_le_sum
        intro i _
        have := l18_tail P hP0 (fun q : (Σ i : Fin h, Fin (n i)) => q.1 = i) δ
          (fun T hT => hP i T hT) (⌊μ * n i⌋₊ + 1)
        rw [l18_block_card] at this
        exact this
    _ ≤ ∑ i : Fin h, b ^ (μ * n i) := by
        apply Finset.sum_le_sum
        intro i _
        exact l18_numeric μ δ hμ₀ hμ₁ hδ0 hδ (n i) _ (by push_cast; exact Nat.lt_floor_add_one _)
    _ ≤ ∑ i : Fin h, b ^ (μ * nmin) := by
        apply Finset.sum_le_sum
        intro i _
        apply Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 (by positivity)
        apply mul_le_mul_of_nonneg_left _ hμ₀.le
        exact_mod_cast Finset.inf'_le n (Finset.mem_univ i)
    _ = h * b ^ (μ * nmin) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma l18_single_mul {α β : Type} [Fintype α] [DecidableEq α] (M : Matrix β α ℂ) (N : Matrix α β ℂ)
    (a a' : α) (i l : β) :
    (M * Matrix.single a a' (1 : ℂ) * N) i l = M i a * N a' l := by
  have h1 : ∀ x, (M * Matrix.single a a' (1 : ℂ)) i x = if x = a' then M i a else 0 := by
    intro x
    by_cases hx : x = a'
    · subst hx
      rw [if_pos rfl, Matrix.mul_single_apply_same, mul_one]
    · rw [if_neg hx, Matrix.mul_single_apply_of_ne _ _ _ _ _ hx]
  rw [Matrix.mul_apply]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma l18_sum_sum_single {γ : Type} [Fintype γ] [DecidableEq γ] (f : γ → γ → ℂ) (p2 q2 : γ) :
    ∑ c, ∑ c', f c c' * Matrix.single c c' (1 : ℂ) p2 q2 = f p2 q2 := by
  rw [Finset.sum_eq_single p2]
  · rw [Finset.sum_eq_single q2]
    · simp [Matrix.single_apply]
    · intro c' _ hc'
      simp [Matrix.single_apply, hc']
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro c' _
    simp [Matrix.single_apply, hc]
  · simp

lemma l18_tensor_kraus {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {k : ℕ} (K : Fin k → Matrix β α ℂ) :
    tensorChan (krausMap K) (id : Chan γ γ) =
      krausMap (fun j => Matrix.kroneckerMap (· * ·) (K j) (1 : Matrix γ γ ℂ)) := by
  funext ρ
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [tensorChan, krausMap, Matrix.of_apply, id, Matrix.sum_apply, l18_single_mul]
  have hL : ∀ a a', ∑ c, ∑ c', ρ (a, c) (a', c') * (∑ j, K j p1 a * (K j)ᴴ a' q1) *
      Matrix.single c c' (1 : ℂ) p2 q2 = ρ (a, p2) (a', q2) * (∑ j, K j p1 a * (K j)ᴴ a' q1) :=
    fun a a' => l18_sum_sum_single (fun c c' => ρ (a, c) (a', c') * (∑ j, K j p1 a * (K j)ᴴ a' q1)) p2 q2
  simp only [hL]
  have hR : ∀ j, (Matrix.kroneckerMap (· * ·) (K j) (1 : Matrix γ γ ℂ) * ρ *
      (Matrix.kroneckerMap (· * ·) (K j) (1 : Matrix γ γ ℂ))ᴴ) (p1, p2) (q1, q2) =
        ∑ a, ∑ a', K j p1 a * ρ (a, p2) (a', q2) * (K j)ᴴ a' q1 := by
    intro j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, star_mul', star_one, star_zero, apply_ite star]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a' _
    rw [Finset.sum_mul]
  simp only [hR]
  calc _ = ∑ a : α, ∑ a' : α, ∑ j, ρ (a, p2) (a', q2) * (K j p1 a * (K j)ᴴ a' q1) := by
        simp only [Finset.mul_sum]
    _ = ∑ a : α, ∑ j, ∑ a' : α, ρ (a, p2) (a', q2) * (K j p1 a * (K j)ᴴ a' q1) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ j, ∑ a : α, ∑ a' : α, ρ (a, p2) (a', q2) * (K j p1 a * (K j)ᴴ a' q1) :=
        Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro a' _
        ring



lemma l18_reindex_kraus {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) {k : ℕ}
    (L : Fin k → Matrix β β ℂ) :
    reindexChan e.symm ∘ krausMap L ∘ reindexChan e = krausMap (fun j => (L j).submatrix e e) := by
  funext ρ
  simp only [Function.comp, reindexChan, krausMap, Equiv.symm_symm]
  have key : ∀ l, (L l * ρ.submatrix e.symm e.symm * (L l)ᴴ).submatrix e e =
      (L l).submatrix e e * ρ * ((L l).submatrix e e)ᴴ := by
    intro l
    rw [← Matrix.submatrix_mul_equiv _ _ _ e _, ← Matrix.submatrix_mul_equiv _ _ _ e _,
      Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      Matrix.conjTranspose_submatrix]
  have hsum : ∀ (X : Fin k → Matrix β β ℂ), (∑ l, X l).submatrix e e = ∑ l, (X l).submatrix e e := by
    intro X
    ext i j
    simp [Matrix.sum_apply]
  rw [hsum]
  simp only [key]

lemma l18_split_apply {Q R : Type} [Fintype Q] [DecidableEq Q] (A : Finset Q) (x : Qb Q) (r : R) :
    splitIn R A (x, r) = (((fun q : {q // q ∈ A} => x q), r), (fun q : {q // q ∉ A} => x q)) := by
  simp [splitIn]

lemma l18_split_symm_apply {Q R : Type} [Fintype Q] [DecidableEq Q] (A : Finset Q)
    (y : Qb {q // q ∈ A}) (r : R) (z : Qb {q // q ∉ A}) :
    (splitIn R A).symm ((y, r), z) = ((fun q => if h : q ∈ A then y ⟨q, h⟩ else z ⟨q, h⟩), r) := by
  simp [splitIn]
  rfl

lemma l18_idOutside_kraus {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (A : Finset Q) (M : Chan (Qb Q × R) (Qb Q × R)) (hM : IsIdOutside A M) :
    ∃ (k : ℕ) (K : Fin k → Matrix (Qb Q × R) (Qb Q × R) ℂ),
      IsKrausNormalized K ∧ M = krausMap K ∧ ∀ j, ActsWithin A (K j) := by
  obtain ⟨N, ⟨k, K', hK'n, hN⟩, hM⟩ := hM
  refine ⟨k, fun j => (K' j ⊗ₖ (1 : Matrix (Qb {q // q ∉ A}) (Qb {q // q ∉ A}) ℂ)).submatrix
    (splitIn R A) (splitIn R A), ?_, ?_, ?_⟩
  · unfold IsKrausNormalized at hK'n ⊢
    have h1 : ∀ j, ((K' j ⊗ₖ (1 : Matrix (Qb {q // q ∉ A}) (Qb {q // q ∉ A}) ℂ)).submatrix
        (splitIn R A) (splitIn R A))ᴴ * (K' j ⊗ₖ (1 : Matrix (Qb {q // q ∉ A})
          (Qb {q // q ∉ A}) ℂ)).submatrix (splitIn R A) (splitIn R A) =
        (((K' j)ᴴ * K' j) ⊗ₖ (1 : Matrix (Qb {q // q ∉ A}) (Qb {q // q ∉ A}) ℂ)).submatrix
          (splitIn R A) (splitIn R A) := by
      intro j
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    simp only [h1]
    have h2 : ∑ j, (((K' j)ᴴ * K' j) ⊗ₖ (1 : Matrix (Qb {q // q ∉ A}) (Qb {q // q ∉ A}) ℂ)).submatrix
          (splitIn R A) (splitIn R A) =
        ((∑ j, (K' j)ᴴ * K' j) ⊗ₖ (1 : Matrix (Qb {q // q ∉ A}) (Qb {q // q ∉ A}) ℂ)).submatrix
          (splitIn R A) (splitIn R A) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h2, hK'n, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · rw [hM, hN, l18_tensor_kraus, l18_reindex_kraus]
  · intro j
    refine ⟨K' j, ?_⟩
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

lemma l18_actsWithin_entry {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] (A : Finset Q)
    (E : Matrix (Qb Q × R) (Qb Q × R) ℂ)
    (E' : Matrix (Qb {q // q ∈ A} × R) (Qb {q // q ∈ A} × R) ℂ)
    (hE : E.submatrix (splitIn R A).symm (splitIn R A).symm = Matrix.kroneckerMap (· * ·) E' 1)
    (x x' : Qb Q) (r r' : R) :
    E (x, r) (x', r') = E' ((fun q : {q // q ∈ A} => x q), r) ((fun q : {q // q ∈ A} => x' q), r') *
      (if (∀ q : {q // q ∉ A}, x q = x' q) then 1 else 0) := by
  have := congrFun (congrFun hE (splitIn R A (x, r))) (splitIn R A (x', r'))
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply] at this
  rw [this, l18_split_apply, l18_split_apply]
  congr 1
  by_cases h : ∀ q : {q // q ∉ A}, x q = x' q
  · rw [if_pos h, if_pos (funext h)]
  · rw [if_neg h, if_neg (fun h' => h (fun q => congrFun h' q))]

lemma l18_actsWithin_mono {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] {A B : Finset Q}
    (hAB : A ⊆ B) {E : Matrix (Qb Q × R) (Qb Q × R) ℂ} (hE : ActsWithin A E) : ActsWithin B E := by
  classical
  obtain ⟨E', hE'⟩ := hE
  refine ⟨fun yr yr' => E' ((fun q : {q // q ∈ A} => yr.1 ⟨q.1, hAB q.2⟩), yr.2)
      ((fun q : {q // q ∈ A} => yr'.1 ⟨q.1, hAB q.2⟩), yr'.2) *
        (if (∀ q : {q // q ∈ B}, q.1 ∉ A → yr.1 q = yr'.1 q) then 1 else 0), ?_⟩
  ext ⟨⟨y, r⟩, z⟩ ⟨⟨y', r'⟩, z'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    l18_split_symm_apply]
  rw [l18_actsWithin_entry A E E' hE']
  have hy : (fun q : {q // q ∈ A} => (fun q => if h : q ∈ B then y ⟨q, h⟩ else z ⟨q, h⟩) q.1) =
      (fun q : {q // q ∈ A} => y ⟨q.1, hAB q.2⟩) := by
    funext q
    simp [hAB q.2]
  have hy' : (fun q : {q // q ∈ A} => (fun q => if h : q ∈ B then y' ⟨q, h⟩ else z' ⟨q, h⟩) q.1) =
      (fun q : {q // q ∈ A} => y' ⟨q.1, hAB q.2⟩) := by
    funext q
    simp [hAB q.2]
  simp only at hy hy'
  rw [hy, hy']
  simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply]
  rw [mul_assoc]
  congr 1
  by_cases h1 : ∀ q : {q // q ∈ B}, q.1 ∉ A → y q = y' q
  · by_cases h2 : z = z'
    · rw [if_pos h1, if_pos h2, if_pos]
      · ring
      intro q
      by_cases hqB : q.1 ∈ B
      · simp only [dif_pos hqB]
        exact h1 ⟨q.1, hqB⟩ q.2
      · simp only [dif_neg hqB]
        rw [h2]
    · rw [if_pos h1, if_neg h2, if_neg]
      · ring
      intro h
      apply h2
      funext q
      have := h ⟨q.1, fun hA => q.2 (hAB hA)⟩
      simp only [dif_neg q.2] at this
      exact this
  · rw [if_neg h1, if_neg]
    · ring
    intro h
    apply h1
    intro q hqA
    have := h ⟨q.1, hqA⟩
    simp only [dif_pos q.2] at this
    exact this

lemma l18_mixture {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (s : Finset (Finset Q)) (w : Finset Q → ℝ) (hw0 : ∀ A ∈ s, 0 ≤ w A) (hw1 : ∑ A ∈ s, w A = 1)
    (M : Finset Q → Chan (Qb Q × R) (Qb Q × R)) (hM : ∀ A, IsIdOutside A (M A)) :
    ∃ (k : ℕ) (K : Fin k → Matrix (Qb Q × R) (Qb Q × R) ℂ),
      IsKrausNormalized K ∧ (fun ρ => ∑ A ∈ s, ((w A : ℝ) : ℂ) • M A ρ) = krausMap K ∧
      ∀ j, ∃ A ∈ s, ∃ (c : ℂ) (E : Matrix (Qb Q × R) (Qb Q × R) ℂ), ActsWithin A E ∧ K j = c • E := by
  classical
  choose kA KA hKAn hKAM hKAact using fun A => l18_idOutside_kraus A (M A) (hM A)
  let F : (Σ A : s, Fin (kA A.1)) → Matrix (Qb Q × R) (Qb Q × R) ℂ :=
    fun σ => ((Real.sqrt (w σ.1.1) : ℝ) : ℂ) • KA σ.1.1 σ.2
  have hsq : ∀ A : s, ((Real.sqrt (w A.1) : ℝ) : ℂ) * ((Real.sqrt (w A.1) : ℝ) : ℂ) = ((w A.1 : ℝ) : ℂ) := by
    intro A
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 A.1 A.2)]
  have hstar : ∀ A : s, star ((Real.sqrt (w A.1) : ℝ) : ℂ) = ((Real.sqrt (w A.1) : ℝ) : ℂ) := by
    intro A
    exact Complex.conj_ofReal _
  let e := Fintype.equivFin (Σ A : s, Fin (kA A.1))
  refine ⟨Fintype.card (Σ A : s, Fin (kA A.1)), fun j => F (e.symm j), ?_, ?_, ?_⟩
  · unfold IsKrausNormalized
    rw [Equiv.sum_comp e.symm (fun σ => (F σ)ᴴ * F σ), Fintype.sum_sigma]
    have h1 : ∀ (A : s) (j : Fin (kA A.1)), (F ⟨A, j⟩)ᴴ * F ⟨A, j⟩ =
        ((w A.1 : ℝ) : ℂ) • ((KA A.1 j)ᴴ * KA A.1 j) := by
      intro A j
      simp only [F, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hstar, hsq]
    simp only [h1, ← Finset.smul_sum]
    have h2 : ∀ A : s, ∑ j, (KA A.1 j)ᴴ * KA A.1 j = 1 := fun A => hKAn A.1
    simp only [h2]
    rw [← Finset.sum_smul, Finset.sum_coe_sort s (fun A => ((w A : ℝ) : ℂ)), ← Complex.ofReal_sum,
      hw1, Complex.ofReal_one, one_smul]
  · funext ρ
    simp only [krausMap]
    rw [Equiv.sum_comp e.symm (fun σ => F σ * ρ * (F σ)ᴴ), Fintype.sum_sigma]
    have h1 : ∀ (A : s) (j : Fin (kA A.1)), F ⟨A, j⟩ * ρ * (F ⟨A, j⟩)ᴴ =
        ((w A.1 : ℝ) : ℂ) • (KA A.1 j * ρ * (KA A.1 j)ᴴ) := by
      intro A j
      simp only [F, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hstar, hsq]
    simp only [h1, ← Finset.smul_sum]
    have h2 : ∀ A : s, ∑ j, KA A.1 j * ρ * (KA A.1 j)ᴴ = M A.1 ρ := by
      intro A
      rw [hKAM A.1]
      rfl
    simp only [h2]
    exact (Finset.sum_coe_sort s (fun A => ((w A : ℝ) : ℂ) • M A ρ)).symm
  · intro j
    exact ⟨(e.symm j).1.1, (e.symm j).1.2, _, KA (e.symm j).1.1 (e.symm j).2,
      hKAact _ _, rfl⟩

lemma l18_opWeight {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] (p : Q → Prop)
    [DecidablePred p] (A : Finset Q) (z : ℝ) (hz : ((A.filter p).card : ℝ) ≤ z) (c : ℂ)
    (E : Matrix (Qb Q × R) (Qb Q × R) ℂ) (hE : ActsWithin A E) :
    OpWeightLE (Finset.univ.filter p) z (c • E) := by
  classical
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨A.filter p, ?_, hz, ?_⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · apply l18_actsWithin_mono _ hE
    intro q hq
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    by_cases hp : p q
    · exact Or.inr ⟨hq, hp⟩
    · exact Or.inl ⟨Finset.mem_univ _, fun h => hp h.2⟩

lemma l18_tau {h : ℕ} (hh : 0 < h) (n : Fin h → ℕ) (μ δ : ℝ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hδ : δ < (2 : ℝ) ^ (-(h2 μ / μ)))
    (P : Finset (Σ i : Fin h, Fin (n i)) → ℝ) (hP0 : ∀ A, 0 ≤ P A)
    (hP : ∀ (i : Fin h) (T : Finset (Σ i : Fin h, Fin (n i))), (∀ q ∈ T, q.1 = i) →
      ∑ A ∈ Finset.univ.filter (fun A => T ⊆ A), P A ≤ δ ^ T.card) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
        ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)), P A ≤
      h * ((2 : ℝ) ^ (h2 μ / μ) * δ) ^ (μ * (Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n : ℕ)) := by
  classical
  rcases le_or_gt 0 δ with hδ0 | hδneg
  · exact l18_bad_bound hh n μ δ hμ₀ hμ₁ hδ0 hδ P hP0 hP
  · by_cases hn : ∃ i, 0 < n i
    · exfalso
      obtain ⟨i, hi⟩ := hn
      have h1 := hP i {⟨i, ⟨0, hi⟩⟩} (by simp)
      rw [Finset.card_singleton, pow_one] at h1
      have h0 : 0 ≤ ∑ A ∈ Finset.univ.filter
          (fun A : Finset (Σ i : Fin h, Fin (n i)) => {⟨i, ⟨0, hi⟩⟩} ⊆ A), P A :=
        Finset.sum_nonneg (fun A _ => hP0 A)
      linarith
    · push Not at hn
      have hbad : Finset.univ.filter (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
          ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro A _ ⟨i, hi⟩
        have hc : (A.filter fun q => q.1 = i).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _ _
          have h1 := q.2.isLt
          have h2 := hn q.1
          omega
        rw [hc, Nat.cast_zero] at hi
        have : 0 ≤ μ * n i := by positivity
        linarith
      rw [hbad, Finset.sum_empty]
      have hnmin : Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n = 0 := by
        have h1 := Finset.inf'_le n (Finset.mem_univ (⟨0, hh⟩ : Fin h))
        have h2 := hn ⟨0, hh⟩
        omega
      rw [hnmin, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      positivity

theorem solution (μ δ : ℝ) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ : δ < (2 : ℝ) ^ (-(h2 μ / μ))) :
    (∀ (h : ℕ) (hh : 0 < h) (n : Fin h → ℕ) (R : Type) [Fintype R] [DecidableEq R]
        (W : Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R)),
        IsLocalStochastic (fun q : Σ i : Fin h, Fin (n i) => q.1) (fun _ => δ) W →
        ∃ (τ : ℝ) (N Z : Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R)),
          0 ≤ τ ∧ τ ≤ 1 ∧
          τ ≤ h * ((2 : ℝ) ^ (h2 μ / μ) * δ) ^
            (μ * (Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n : ℕ)) ∧
          IsChannel N ∧ (∀ i, ChanWeightLE (Finset.univ.filter fun q => q.1 = i) (μ * n i) N) ∧
          IsChannel Z ∧ W = mix τ N Z) ∧
    (∀ (h : ℕ), 0 < h → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : Fin h → ℕ), (∀ i, n₀ ≤ n i) →
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (W : Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R))
          (P : Finset (Σ i : Fin h, Fin (n i)) → ℝ)
          (N : Finset (Σ i : Fin h, Fin (n i)) →
            Chan (Qb (Σ i : Fin h, Fin (n i)) × R) (Qb (Σ i : Fin h, Fin (n i)) × R)),
          IsLSDecomp (fun q : Σ i : Fin h, Fin (n i) => q.1) (fun _ => δ) W P N →
          ∑ A ∈ Finset.univ.filter
              (fun A : Finset (Σ i : Fin h, Fin (n i)) =>
                ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ)), P A ≤ ε) := by
  classical
  refine ⟨?_, ?_⟩
  · intro h hh n R _ _ W hW
    obtain ⟨P, Nf, hP0, hP1, hNf, hWeq, hPT⟩ := hW
    set bad : Finset (Σ i : Fin h, Fin (n i)) → Prop :=
      fun A => ∃ i, μ * n i < ((A.filter fun q => q.1 = i).card : ℝ) with hbaddef
    set Bd := Finset.univ.filter bad with hBd
    set G := Finset.univ.filter (fun A => ¬ bad A) with hG
    set τ := ∑ A ∈ Bd, P A with hτdef
    have hτ0 : 0 ≤ τ := Finset.sum_nonneg (fun A _ => hP0 A)
    have hsplit : τ + ∑ A ∈ G, P A = 1 := by
      rw [← hP1, hτdef, hBd, hG]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ bad P
    have hG0 : 0 ≤ ∑ A ∈ G, P A := Finset.sum_nonneg (fun A _ => hP0 A)
    have hτ1 : τ ≤ 1 := by linarith
    have hτb := l18_tau hh n μ δ hμ₀ hμ₁ hδ P hP0 (fun i T hT => hPT i T hT)
    have hempty_good : ¬ bad ∅ := by
      rintro ⟨i, hi⟩
      simp at hi
      have : 0 ≤ μ * n i := by positivity
      linarith
    -- the low-weight part
    obtain ⟨sN, wN, hsN, hwN0, hwN1, hNeq⟩ : ∃ (s : Finset (Finset (Σ i : Fin h, Fin (n i))))
        (w : Finset (Σ i : Fin h, Fin (n i)) → ℝ), (∀ A ∈ s, ¬ bad A) ∧ (∀ A ∈ s, 0 ≤ w A) ∧
        ∑ A ∈ s, w A = 1 ∧ ∀ ρ, ((1 - τ : ℝ) : ℂ) • (∑ A ∈ s, ((w A : ℝ) : ℂ) • Nf A ρ) =
          ∑ A ∈ G, ((P A : ℝ) : ℂ) • Nf A ρ := by
      by_cases hlt : τ < 1
      · refine ⟨G, fun A => P A / (1 - τ), fun A hA => (Finset.mem_filter.mp hA).2,
          fun A _ => div_nonneg (hP0 A) (by linarith), ?_, ?_⟩
        · rw [← Finset.sum_div, div_eq_one_iff_eq (by linarith)]
          linarith
        · intro ρ
          have h1τ : (1 - τ) ≠ 0 := (sub_pos.mpr hlt).ne'
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro A _
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          field_simp [h1τ]
      · have hτeq : τ = 1 := le_antisymm hτ1 (not_lt.mp hlt)
        refine ⟨{∅}, fun _ => 1, by simpa using hempty_good, fun _ _ => zero_le_one, by simp, ?_⟩
        intro ρ
        have hG' : ∑ A ∈ G, P A = 0 := by linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun A _ => hP0 A)] at hG'
        rw [hτeq, sub_self, Complex.ofReal_zero, zero_smul]
        symm
        apply Finset.sum_eq_zero
        intro A hA
        rw [hG' A hA, Complex.ofReal_zero, zero_smul]
    -- the high-weight part
    obtain ⟨sZ, wZ, hwZ0, hwZ1, hZeq⟩ : ∃ (s : Finset (Finset (Σ i : Fin h, Fin (n i))))
        (w : Finset (Σ i : Fin h, Fin (n i)) → ℝ), (∀ A ∈ s, 0 ≤ w A) ∧
        ∑ A ∈ s, w A = 1 ∧ ∀ ρ, ((τ : ℝ) : ℂ) • (∑ A ∈ s, ((w A : ℝ) : ℂ) • Nf A ρ) =
          ∑ A ∈ Bd, ((P A : ℝ) : ℂ) • Nf A ρ := by
      by_cases hpos : 0 < τ
      · refine ⟨Bd, fun A => P A / τ, fun A _ => div_nonneg (hP0 A) hτ0, ?_, ?_⟩
        · rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
        · intro ρ
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro A _
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          field_simp [hpos.ne']
      · have hτeq : τ = 0 := le_antisymm (not_lt.mp hpos) hτ0
        refine ⟨{∅}, fun _ => 1, fun _ _ => zero_le_one, by simp, ?_⟩
        intro ρ
        have hB' : ∑ A ∈ Bd, P A = 0 := hτeq
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun A _ => hP0 A)] at hB'
        rw [hτeq, Complex.ofReal_zero, zero_smul]
        symm
        apply Finset.sum_eq_zero
        intro A hA
        rw [hB' A hA, Complex.ofReal_zero, zero_smul]
    obtain ⟨kN, KN, hKNn, hKNeq, hKNact⟩ := l18_mixture sN wN hwN0 hwN1 Nf hNf
    obtain ⟨kZ, KZ, hKZn, hKZeq, _⟩ := l18_mixture sZ wZ hwZ0 hwZ1 Nf hNf
    refine ⟨τ, fun ρ => ∑ A ∈ sN, ((wN A : ℝ) : ℂ) • Nf A ρ,
      fun ρ => ∑ A ∈ sZ, ((wZ A : ℝ) : ℂ) • Nf A ρ, hτ0, hτ1, hτb, ⟨kN, KN, hKNn, hKNeq⟩, ?_,
      ⟨kZ, KZ, hKZn, hKZeq⟩, ?_⟩
    · intro i
      refine ⟨kN, KN, hKNn, hKNeq, fun j => ?_⟩
      obtain ⟨A, hA, c, E, hE, hKj⟩ := hKNact j
      rw [hKj]
      apply l18_opWeight (fun q : Σ i : Fin h, Fin (n i) => q.1 = i) A (μ * n i) _ c E hE
      have := hsN A hA
      simp only [hbaddef, not_exists, not_lt] at this
      exact this i
    · rw [hWeq]
      funext ρ
      simp only [mix]
      rw [hNeq ρ, hZeq ρ, hBd, hG, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ bad _).symm
  · intro h hh ε hε
    rcases le_or_gt 0 δ with hδ0 | hδneg
    · set b := (2 : ℝ) ^ (h2 μ / μ) * δ with hbdef
      have hb0 : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hδ0
      have hb1 : b < 1 := by
        have h2pos : 0 < (2 : ℝ) ^ (h2 μ / μ) := Real.rpow_pos_of_pos (by norm_num) _
        have : (2 : ℝ) ^ (h2 μ / μ) * (2 : ℝ) ^ (-(h2 μ / μ)) = 1 := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        calc b = (2 : ℝ) ^ (h2 μ / μ) * δ := rfl
          _ < (2 : ℝ) ^ (h2 μ / μ) * (2 : ℝ) ^ (-(h2 μ / μ)) :=
              mul_lt_mul_of_pos_left hδ h2pos
          _ = 1 := this
      have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
      obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, (h : ℝ) * b ^ (μ * n₀) ≤ ε := by
        rcases eq_or_lt_of_le hb0 with hbz | hbpos
        · refine ⟨1, ?_⟩
          rw [← hbz, Nat.cast_one, mul_one, Real.zero_rpow hμ₀.ne', mul_zero]
          exact hε.le
        · have hbμ : b ^ μ < 1 := Real.rpow_lt_one hb0 hb1 hμ₀
          obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hhpos) hbμ
          refine ⟨m, ?_⟩
          have e : b ^ (μ * (m : ℝ)) = (b ^ μ) ^ m := by
            rw [Real.rpow_mul hb0, Real.rpow_natCast]
          rw [e]
          rw [lt_div_iff₀ hhpos] at hm
          linarith
      refine ⟨n₀, fun n hn R _ _ W P N hdec => ?_⟩
      obtain ⟨hP0, _, _, _, hPT⟩ := hdec
      calc _ ≤ h * b ^ (μ * (Finset.univ.inf' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ n : ℕ)) :=
            l18_bad_bound hh n μ δ hμ₀ hμ₁ hδ0 hδ P hP0 (fun i T hT => hPT i T hT)
        _ ≤ h * b ^ (μ * n₀) := by
            apply mul_le_mul_of_nonneg_left _ hhpos.le
            apply Real.rpow_le_rpow_of_exponent_ge' hb0 hb1.le (by positivity)
            apply mul_le_mul_of_nonneg_left _ hμ₀.le
            exact_mod_cast Finset.le_inf' _ _ (fun i _ => hn i)
        _ ≤ ε := hn₀
    · refine ⟨1, fun n hn R _ _ W P N hdec => ?_⟩
      exfalso
      obtain ⟨hP0, _, _, _, hPT⟩ := hdec
      have hi : 0 < n ⟨0, hh⟩ := hn ⟨0, hh⟩
      have h1 := hPT ⟨0, hh⟩ {⟨⟨0, hh⟩, ⟨0, hi⟩⟩} (by simp)
      simp only [Finset.card_singleton, pow_one] at h1
      have h0 : 0 ≤ ∑ A ∈ Finset.univ.filter
          (fun A : Finset (Σ i : Fin h, Fin (n i)) => {⟨⟨0, hh⟩, ⟨0, hi⟩⟩} ⊆ A), P A :=
        Finset.sum_nonneg (fun A _ => hP0 A)
      linarith
