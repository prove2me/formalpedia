-- Prove2me | solution 1 for GaussToomCook.lemma_9_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:44:28.437367+00:00
-- url     : https://prove2.me/submissions/2081be55-3c64-4d3c-8d9c-effd4bef7ddb

import Mathlib
import Definitions.hex_aa.hex_16.Def_GaussToomCook_IsSmithNF

open GaussToomCook

namespace P2M_6dda7b96

open Matrix

variable {R : Type*} [CommRing R]

/-- One-sided Cauchy–Binet expansion of the determinant of a product of rectangular matrices. -/
theorem det_mul_expand {n N : ℕ} (X : Matrix (Fin n) (Fin N) R) (Y : Matrix (Fin N) (Fin n) R) :
    (X * Y).det = ∑ p : Fin n → Fin N, (∏ i, X i (p i)) * (Y.submatrix p id).det := by
  let F : (Fin n → R) [⋀^Fin n]→ₗ[R] R := detRowAlternating
  let v : Fin n → Fin N → (Fin n → R) := fun i l => X i l • (fun j => Y l j)
  have key := F.toMultilinearMap.map_sum v
  have e : (fun i => ∑ l, v i l) = ((X * Y : Matrix (Fin n) (Fin n) R) : Fin n → Fin n → R) := by
    funext i j
    simp [v, Matrix.mul_apply, Finset.sum_apply]
  have h1 : (X * Y).det = F.toMultilinearMap (fun i => ∑ l, v i l) := by
    rw [e]; rfl
  rw [h1, key]
  apply Finset.sum_congr rfl
  intro p _
  simp only [v]
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem dvd_minor_mul_left {n M N K : ℕ} (P : Matrix (Fin M) (Fin N) R) (Q : Matrix (Fin N) (Fin K) R)
    (c : R) (h : ∀ (p : Fin n → Fin N) (g : Fin n → Fin K), c ∣ (Q.submatrix p g).det) :
    ∀ (f : Fin n → Fin M) (g : Fin n → Fin K), c ∣ ((P * Q).submatrix f g).det := by
  intro f g
  rw [Matrix.submatrix_mul P Q f id g Function.bijective_id, det_mul_expand]
  apply Finset.dvd_sum
  intro p _
  apply Dvd.dvd.mul_left
  simpa [Matrix.submatrix_submatrix] using h p g

theorem dvd_minor_mul_right {n M N K : ℕ} (P : Matrix (Fin M) (Fin N) R) (Q : Matrix (Fin N) (Fin K) R)
    (c : R) (h : ∀ (f : Fin n → Fin M) (p : Fin n → Fin N), c ∣ (P.submatrix f p).det) :
    ∀ (f : Fin n → Fin M) (g : Fin n → Fin K), c ∣ ((P * Q).submatrix f g).det := by
  intro f g
  have h' : ∀ (p : Fin n → Fin N) (f : Fin n → Fin M), c ∣ (Pᵀ.submatrix p f).det := by
    intro p f
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact h f p
  have := dvd_minor_mul_left Qᵀ Pᵀ c h' g f
  rw [← Matrix.transpose_mul, ← Matrix.transpose_submatrix, Matrix.det_transpose] at this
  exact this

theorem dvd_all_minors {n N K : ℕ} (M : Matrix (Fin N) (Fin K) R) (c : R)
    (h : ∀ (f : Fin n → Fin N) (g : Fin n → Fin K), StrictMono f → StrictMono g →
      c ∣ (M.submatrix f g).det) :
    ∀ (f : Fin n → Fin N) (g : Fin n → Fin K), c ∣ (M.submatrix f g).det := by
  intro f g
  by_cases hf : Function.Injective f
  swap
  · rw [Function.Injective] at hf
    push_neg at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    rw [Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])]
    exact dvd_zero c
  by_cases hg : Function.Injective g
  swap
  · rw [Function.Injective] at hg
    push_neg at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    rw [Matrix.det_zero_of_column_eq hne (by intro k; simp [hij])]
    exact dvd_zero c
  set σ := Tuple.sort f
  set τ := Tuple.sort g
  have hf' : StrictMono (f ∘ σ) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)
  have hg' : StrictMono (g ∘ τ) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp τ.injective)
  have key : M.submatrix f g =
      ((M.submatrix (f ∘ σ) (g ∘ τ)).submatrix σ.symm id).submatrix id τ.symm := by
    ext i j; simp
  rw [key, Matrix.det_permute', Matrix.det_permute]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (h _ _ hf' hg') _) _

theorem prefixProd_eq {n N : ℕ} (d : Fin N → R) (hn : n ≤ N) :
    prefixProd d n = ∏ k : Fin n, d (Fin.castLE hn k) := by
  unfold prefixProd
  symm
  apply Finset.prod_nbij (fun k => Fin.castLE hn k)
  · intro k _
    simp [Finset.mem_filter]
  · intro a _ b _ h
    exact Fin.castLE_injective hn h
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    exact ⟨⟨j, hj⟩, by simp, rfl⟩
  · intro k _
    rfl

theorem le_of_strictMono {n N : ℕ} {g : Fin n → Fin N} (hg : StrictMono g) (k : Fin n) :
    (k : ℕ) ≤ g k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 : g ⟨m, by omega⟩ < g ⟨m + 1, hk⟩ := hg (by simp [Fin.lt_def])
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega

theorem prefix_dvd {n N : ℕ} (d : Fin N → R) (hd : ∀ i j : Fin N, i ≤ j → d i ∣ d j) (hn : n ≤ N)
    (g : Fin n → Fin N) (hg : StrictMono g) : prefixProd d n ∣ ∏ k, d (g k) := by
  rw [prefixProd_eq d hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro k _
  apply hd
  rw [Fin.le_def]
  simpa using le_of_strictMono hg k

theorem dvd_minor_diag {n N : ℕ} (d : Fin N → R) (hd : ∀ i j : Fin N, i ≤ j → d i ∣ d j)
    (hn : n ≤ N) (c : R) (hc : c ∣ prefixProd d n) (f g : Fin n → Fin N) (hf : StrictMono f)
    (hg : StrictMono g) : c ∣ ((diagonal d).submatrix f g).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply Dvd.dvd.mul_left
  apply hc.trans
  by_cases h : ∀ k, f (σ k) = g k
  · have : ∏ k, (diagonal d).submatrix f g (σ k) k = ∏ k, d (g k) := by
      apply Finset.prod_congr rfl
      intro k _
      simp [Matrix.submatrix_apply, h k]
    rw [this]
    exact prefix_dvd d hd hn g hg
  · push_neg at h
    obtain ⟨k, hk⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k)
      (by simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hk])]
    exact dvd_zero _

theorem dvd_minor_diag_mul_diag {n N : ℕ} (dA dB : Fin N → R)
    (hdA : ∀ i j : Fin N, i ≤ j → dA i ∣ dA j) (hdB : ∀ i j : Fin N, i ≤ j → dB i ∣ dB j)
    (hn : n ≤ N) (W : Matrix (Fin N) (Fin N) R) (f g : Fin n → Fin N) (hf : StrictMono f)
    (hg : StrictMono g) :
    prefixProd dA n * prefixProd dB n ∣ ((diagonal dA * W * diagonal dB).submatrix f g).det := by
  have e : (diagonal dA * W * diagonal dB).submatrix f g =
      diagonal (dA ∘ f) * W.submatrix f g * diagonal (dB ∘ g) := by
    ext a b
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h1 := prefix_dvd dA hdA hn f hf
  have h2 := prefix_dvd dB hdB hn g hg
  simp only [Function.comp_apply]
  exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2

end P2M_6dda7b96

open P2M_6dda7b96

theorem solution {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (UA VA UB VB UC VC : Matrix (Fin n) (Fin n) R) (dA dB dC : Fin n → R)
    (hdA : IsSmithNF A UA VA dA) (hdB : IsSmithNF B UB VB dB) (hdC : IsSmithNF (A * B) UC VC dC)
    (i : ℕ) (hi : i ≤ n) :
    prefixProd dA i * prefixProd dB i ∣ prefixProd dC i := by
  obtain ⟨hUA, hVA, hA', hdA'⟩ := hdA
  obtain ⟨hUB, hVB, hB', hdB'⟩ := hdB
  obtain ⟨hUC, hVC, hC', hdC'⟩ := hdC
  have eA : A = UA⁻¹ * Matrix.diagonal dA * VA⁻¹ := by
    rw [← hA', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUA,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVA, Matrix.mul_one]
  have eB : B = UB⁻¹ * Matrix.diagonal dB * VB⁻¹ := by
    rw [← hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUB,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVB, Matrix.mul_one]
  have eAB : A * B =
      UA⁻¹ * (Matrix.diagonal dA * (VA⁻¹ * UB⁻¹) * Matrix.diagonal dB) * VB⁻¹ := by
    rw [eA, eB]
    simp only [Matrix.mul_assoc]
  have h1 : ∀ f g : Fin i → Fin n, StrictMono f → StrictMono g →
      prefixProd dA i * prefixProd dB i ∣
        ((Matrix.diagonal dA * (VA⁻¹ * UB⁻¹) * Matrix.diagonal dB).submatrix f g).det :=
    fun f g hf hg => dvd_minor_diag_mul_diag dA dB hdA' hdB' hi _ f g hf hg
  have h2 := dvd_all_minors _ _ h1
  have h3 := dvd_minor_mul_left UA⁻¹ _ _ h2
  have h4 := dvd_minor_mul_right _ VB⁻¹ _ h3
  rw [← eAB] at h4
  have h5 := dvd_minor_mul_right _ VC _ (dvd_minor_mul_left UC (A * B) _ h4)
  have h6 := h5 (Fin.castLE hi) (Fin.castLE hi)
  rw [hC', Matrix.submatrix_diagonal _ _ (Fin.castLE_injective hi), Matrix.det_diagonal] at h6
  rw [prefixProd_eq dC hi]
  exact h6

