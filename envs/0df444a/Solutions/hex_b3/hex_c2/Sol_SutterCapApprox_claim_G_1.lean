-- Prove2me | solution 1 for SutterCapApprox.claim_G_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:07:33.615725+00:00
-- url     : https://prove2.me/submissions/3fa9d121-24ba-4d29-830e-47f163ad254f

import Mathlib
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder

namespace SutterG1

open Matrix
open scoped ComplexOrder

variable {M : ℕ}

lemma quad_conj (U V : Matrix (Fin M) (Fin M) ℂ) (hUV : V * U = 1)
    (e : Fin M → ℝ) (c0 c1 c2 : ℝ) :
    c0 • (U * V) + c1 • (U * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)) * V)
      + c2 • ((U * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)) * V)
              * (U * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)) * V))
      = U * Matrix.diagonal (fun i => ((c0 + c1 * e i + c2 * (e i) ^ 2 : ℝ) : ℂ)) * V := by
  classical
  have hmul : ∀ X Y : Matrix (Fin M) (Fin M) ℂ, (U * X * V) * (U * Y * V) = U * (X * Y) * V := by
    intro X Y
    calc (U * X * V) * (U * Y * V) = U * X * (V * U) * Y * V := by
          simp only [Matrix.mul_assoc]
      _ = U * (X * Y) * V := by rw [hUV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hone : U * V = U * (1 : Matrix (Fin M) (Fin M) ℂ) * V := by rw [Matrix.mul_one]
  rw [hmul, hone]
  have hd : c0 • (1 : Matrix (Fin M) (Fin M) ℂ)
      + c1 • Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))
      + c2 • (Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))
              * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)))
      = Matrix.diagonal (fun i => ((c0 + c1 * e i + c2 * (e i) ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul]
      push_cast
      ring
    · simp [Matrix.diagonal_apply_ne, h]
  calc c0 • (U * 1 * V) + c1 • (U * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)) * V)
        + c2 • (U * (Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))
                  * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))) * V)
      = U * (c0 • (1 : Matrix (Fin M) (Fin M) ℂ)
             + c1 • Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))
             + c2 • (Matrix.diagonal (fun i => ((e i : ℝ) : ℂ))
                     * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)))) * V := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [hd]


lemma psd_quad_of_eigs {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (c0 c1 c2 : ℝ)
    (h : ∀ i, 0 ≤ c0 + c1 * hA.eigenvalues i + c2 * (hA.eigenvalues i) ^ 2) :
    (c0 • (1 : Matrix (Fin M) (Fin M) ℂ) + c1 • A + c2 • (A * A)).PosSemidef := by
  classical
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
      * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
      * ((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ))ᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hUV : ((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ))ᴴ
      * (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  have hVU : (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
      * ((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ))ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
    exact Unitary.coe_mul_star_self _
  have key := quad_conj (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
      ((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ))ᴴ hUV hA.eigenvalues c0 c1 c2
  rw [hVU, ← hspec] at key
  rw [key]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
  have := h i
  exact_mod_cast this


/-- A quadratic-form bound transfers to the eigenvalues. -/
lemma eig_abs_le {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) (c : ℝ)
    (h : ∀ v : Fin M → ℂ, |(star v ⬝ᵥ (D *ᵥ v)).re| ≤ c * (star v ⬝ᵥ v).re) (i : Fin M) :
    |hD.eigenvalues i| ≤ c := by
  classical
  set v : Fin M → ℂ := (hD.eigenvectorBasis i).ofLp with hvdef
  have hnorm : ‖hD.eigenvectorBasis i‖ = 1 := hD.eigenvectorBasis.orthonormal.1 i
  have hvv : star v ⬝ᵥ v = 1 := by
    have hin : (inner ℂ (hD.eigenvectorBasis i) (hD.eigenvectorBasis i) : ℂ)
        = ((‖hD.eigenvectorBasis i‖ : ℂ)) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [hnorm] at hin
    rw [PiLp.inner_apply] at hin
    simpa [hvdef, dotProduct, RCLike.inner_apply, Pi.star_apply, Complex.conj_mul'] using hin
  have hmul : D *ᵥ v = hD.eigenvalues i • v := hD.mulVec_eigenvectorBasis i
  have hq : star v ⬝ᵥ (D *ᵥ v) = (hD.eigenvalues i : ℂ) := by
    rw [hmul]
    have : star v ⬝ᵥ (hD.eigenvalues i • v) = (hD.eigenvalues i : ℂ) * (star v ⬝ᵥ v) := by
      simp [dotProduct, Finset.mul_sum, Complex.real_smul, mul_left_comm]
    rw [this, hvv, mul_one]
  have := h v
  rw [hq, hvv] at this
  simpa using this

/-- `|⟨v, Dv⟩| ≤ c⟨v,v⟩` for all `v` implies `D² ≼ c² I`. -/
lemma psd_sq_of_quad_bound {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) (c : ℝ)
    (h : ∀ v : Fin M → ℂ, |(star v ⬝ᵥ (D *ᵥ v)).re| ≤ c * (star v ⬝ᵥ v).re) :
    ((c ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) - D * D).PosSemidef := by
  have key : ((c ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) + (0 : ℝ) • D
      + (-1 : ℝ) • (D * D)).PosSemidef := by
    refine psd_quad_of_eigs hD (c ^ 2) 0 (-1) fun i => ?_
    have hb := eig_abs_le hD c h i
    nlinarith [abs_nonneg (hD.eigenvalues i), sq_abs (hD.eigenvalues i)]
  simpa [sub_eq_add_neg] using key

lemma quad_re_nonneg {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosSemidef) (v : Fin M → ℂ) :
    0 ≤ (star v ⬝ᵥ (P *ᵥ v)).re := by
  have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 v
  exact RCLike.nonneg_iff.mp this |>.1

/-- A positive semidefinite matrix of trace at most one is below the identity. -/
lemma quad_le_of_trace_le {ρ : Matrix (Fin M) (Fin M) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re ≤ 1) (v : Fin M → ℂ) :
    (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  classical
  have hsum : ∑ i, hρ.1.eigenvalues i = ρ.trace.re := by
    have h1 : ρ.trace = ∑ i, ((hρ.1.eigenvalues i : ℝ) : ℂ) := hρ.1.trace_eq_sum_eigenvalues
    have := congrArg Complex.re h1
    simpa using this.symm
  have hle : ∀ i, hρ.1.eigenvalues i ≤ 1 := by
    intro i
    calc hρ.1.eigenvalues i ≤ ∑ j, hρ.1.eigenvalues j :=
          Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
      _ = ρ.trace.re := hsum
      _ ≤ 1 := htr
  have key : ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) + (-1 : ℝ) • ρ
      + (0 : ℝ) • (ρ * ρ)).PosSemidef :=
    psd_quad_of_eigs hρ.1 1 (-1) 0 (fun i => by have := hle i; nlinarith)
  have key2 : ((1 : Matrix (Fin M) (Fin M) ℂ) - ρ).PosSemidef := by simpa [sub_eq_add_neg] using key
  have hq := quad_re_nonneg key2 v
  have hexp : star v ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) - ρ) *ᵥ v)
      = star v ⬝ᵥ v - star v ⬝ᵥ (ρ *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  rw [hexp] at hq
  simp only [Complex.sub_re] at hq
  linarith

open SutterCapApprox

lemma encV_abs (N : ℕ) (r : EncParam N) (j : Fin N) :
    ‖encV N r j‖ ^ 2
      = (∏ i ∈ Finset.range (j : ℕ), Real.sin (coordAt r.1 i)) ^ 2
        * (if (j : ℕ) + 1 < N then Real.cos (coordAt r.1 j) ^ 2 else 1) := by
  classical
  rw [encV]
  rw [norm_mul]
  have hph : ‖(if (j : ℕ) = 0 then (1 : ℂ)
      else Complex.exp (Complex.I * (coordAt r.2 ((j : ℕ) - 1) : ℂ)))‖ = 1 := by
    by_cases h : (j : ℕ) = 0
    · simp [h]
    · rw [if_neg h]
      rw [mul_comm]
      rw [Complex.norm_exp]
      simp
  rw [hph, mul_one]
  rw [Complex.norm_real]
  by_cases h : (j : ℕ) + 1 < N
  · rw [if_pos h, if_pos h, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
  · rw [if_neg h, if_neg h, mul_one, mul_one, Real.norm_eq_abs, sq_abs]

lemma encV_sum (N : ℕ) (hN : 1 ≤ N) (r : EncParam N) :
    ∑ j : Fin N, ‖encV N r j‖ ^ 2 = 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hPsucc : ∀ k : ℕ,
      (∏ i ∈ Finset.range (k + 1), Real.sin (coordAt r.1 i) ^ 2)
        = (∏ i ∈ Finset.range k, Real.sin (coordAt r.1 i) ^ 2) * Real.sin (coordAt r.1 k) ^ 2 :=
    fun k => Finset.prod_range_succ _ _
  have hf : ∀ j : Fin (m + 1), ‖encV (m + 1) r j‖ ^ 2
      = (∏ i ∈ Finset.range (j : ℕ), Real.sin (coordAt r.1 i) ^ 2)
        * (if (j : ℕ) + 1 < m + 1 then Real.cos (coordAt r.1 j) ^ 2 else 1) := by
    intro j
    rw [encV_abs, Finset.prod_pow]
  rw [Finset.sum_congr rfl (fun j _ => hf j)]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (∏ i ∈ Finset.range j, Real.sin (coordAt r.1 i) ^ 2)
      * (if j + 1 < m + 1 then Real.cos (coordAt r.1 j) ^ 2 else 1)) (m + 1)]
  rw [Finset.sum_range_succ]
  have hlast : (∏ i ∈ Finset.range m, Real.sin (coordAt r.1 i) ^ 2)
      * (if m + 1 < m + 1 then Real.cos (coordAt r.1 m) ^ 2 else 1)
      = ∏ i ∈ Finset.range m, Real.sin (coordAt r.1 i) ^ 2 := by
    simp
  rw [hlast]
  have hmid : ∀ j ∈ Finset.range m,
      (∏ i ∈ Finset.range j, Real.sin (coordAt r.1 i) ^ 2)
        * (if j + 1 < m + 1 then Real.cos (coordAt r.1 j) ^ 2 else 1)
      = (∏ i ∈ Finset.range j, Real.sin (coordAt r.1 i) ^ 2)
        - (∏ i ∈ Finset.range (j + 1), Real.sin (coordAt r.1 i) ^ 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega), hPsucc j]
    have hsc := Real.sin_sq_add_cos_sq (coordAt r.1 j)
    linear_combination (∏ i ∈ Finset.range j, Real.sin (coordAt r.1 i) ^ 2) * hsc
  rw [Finset.sum_congr rfl hmid,
    Finset.sum_range_sub' (fun k => ∏ i ∈ Finset.range k, Real.sin (coordAt r.1 i) ^ 2) m]
  simp

lemma encE_psd (N : ℕ) (r : EncParam N) : (encE N r).PosSemidef := by
  classical
  have h : encE N r = (Matrix.of (fun (_ : Fin 1) (j : Fin N) => star (encV N r j)))ᴴ
      * Matrix.of (fun (_ : Fin 1) (j : Fin N) => star (encV N r j)) := by
    ext a b
    simp [encE, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma encE_trace (N : ℕ) (hN : 1 ≤ N) (r : EncParam N) : (encE N r).trace = 1 := by
  classical
  have h : (encE N r).trace = ∑ a, ((‖encV N r a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [encE, Matrix.diag, Complex.mul_conj']
  rw [h, ← Complex.ofReal_sum, encV_sum N hN r, Complex.ofReal_one]

lemma cp_psd {N M : ℕ} {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ}
    (hcp : QAlgorithms.Entanglement.IsCompletelyPositive Φ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  classical
  have hX : (ρ.submatrix (Prod.snd : Fin 1 × Fin N → Fin N) Prod.snd).PosSemidef := by
    exact (Matrix.posSemidef_submatrix_equiv (Equiv.uniqueProd (Fin N) (Fin 1))).mpr hρ
  have hY := hcp 1 _ hX
  have heq : QAlgorithms.idTensorSuperop (Φ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin M) (Fin M) ℂ)
      (ρ.submatrix (Prod.snd : Fin 1 × Fin N → Fin N) Prod.snd)
      = (Φ ρ).submatrix (Prod.snd : Fin 1 × Fin M → Fin M) Prod.snd := by
    rfl
  rw [heq] at hY
  exact (Matrix.posSemidef_submatrix_equiv (Equiv.uniqueProd (Fin M) (Fin 1))).mp hY

theorem claim_G_1' {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (ν : ℝ) (hν : 0 < ν) (xstar : EncParam N)
    (hxstar : xstar ∈ encR N ∧ ∀ x ∈ encR N, fLam Φ lam x ≤ fLam Φ lam xstar)
    (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → EncParam N) (hxs : ∀ j, xs j ∈ encR N)
    (i : Fin n) (x' : EncParam N) (hx' : x' ∈ encR N) :
    (((3 / (n : ℝ)) ^ 2) • (1 : Matrix (Fin M) (Fin M) ℂ)
      - (Tn Φ ν lam xstar xs - Tn Φ ν lam xstar (Function.update xs i x'))
        * (Tn Φ ν lam xstar xs - Tn Φ ν lam xstar (Function.update xs i x'))).PosSemidef := by
  classical
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- every output state is a density matrix
  have hρpsd : ∀ x : EncParam N, (Φ (encE N x)).PosSemidef := fun x => cp_psd hΦ.1 (encE_psd N x)
  have hρtr : ∀ x : EncParam N, (Φ (encE N x)).trace.re = 1 := by
    intro x
    rw [hΦ.2 (encE N x), encE_trace N hN1 x]
    simp
  -- the maximiser fixes `fMax`
  have hmax : fMax Φ lam = fLam Φ lam xstar := by
    refine IsGreatest.csSup_eq ⟨⟨xstar, hxstar.1, rfl⟩, ?_⟩
    rintro a ⟨y, hy, rfl⟩
    exact hxstar.2 y hy
  have hw1 : ∀ x ∈ encR N, (2 : ℝ) ^ (gLam Φ lam x / ν) ≤ 1 := by
    intro x hx
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    have hg : gLam Φ lam x ≤ 0 := by
      rw [gLam, hmax]
      linarith [hxstar.2 x hx]
    exact div_nonpos_of_nonpos_of_nonneg hg hν.le
  have hw0 : ∀ x : EncParam N, 0 < (2 : ℝ) ^ (gLam Φ lam x / ν) :=
    fun x => Real.rpow_pos_of_pos (by norm_num) _
  -- the bounded-difference decomposition
  set F : EncParam N → Matrix (Fin M) (Fin M) ℂ :=
    fun x => ((2 : ℝ) ^ (gLam Φ lam x / ν)) • (Φ (encE N x) - Φ (encE N xstar)) with hFdef
  have hTn : ∀ ys : Fin n → EncParam N,
      Tn Φ ν lam xstar ys = (1 / (n : ℝ)) • ∑ j, F (ys j) := fun ys => rfl
  have hdiff : Tn Φ ν lam xstar xs - Tn Φ ν lam xstar (Function.update xs i x')
      = (1 / (n : ℝ)) • (F (xs i) - F x') := by
    rw [hTn, hTn, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_).trans ?_
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · rw [Function.update_self]
  rw [hdiff]
  -- Hermitian
  have hFherm : ∀ x : EncParam N, (F x).IsHermitian := by
    intro x
    exact Matrix.IsHermitian.smul ((hρpsd x).1.sub (hρpsd xstar).1) rfl
  have hDherm : ((1 / (n : ℝ)) • (F (xs i) - F x')).IsHermitian :=
    Matrix.IsHermitian.smul (((hFherm (xs i)).sub (hFherm x'))) rfl
  refine psd_sq_of_quad_bound hDherm (3 / (n : ℝ)) ?_
  intro v
  -- linearity of the quadratic form
  have hQsmul : ∀ (r : ℝ) (A : Matrix (Fin M) (Fin M) ℂ),
      star v ⬝ᵥ ((r • A) *ᵥ v) = (r : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) := by
    intro r A
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum,
      Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hQsub : ∀ A B : Matrix (Fin M) (Fin M) ℂ,
      star v ⬝ᵥ ((A - B) *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) - star v ⬝ᵥ (B *ᵥ v) := by
    intro A B
    rw [Matrix.sub_mulVec, dotProduct_sub]
  -- the three scalar quantities
  set qv : ℝ := (star v ⬝ᵥ v).re with hqv
  have hqv0 : 0 ≤ qv := by
    have := quad_re_nonneg (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) v
    simpa [hqv] using this
  have hq : ∀ x : EncParam N, 0 ≤ (star v ⬝ᵥ ((Φ (encE N x)) *ᵥ v)).re ∧
      (star v ⬝ᵥ ((Φ (encE N x)) *ᵥ v)).re ≤ qv := by
    intro x
    exact ⟨quad_re_nonneg (hρpsd x) v,
      quad_le_of_trace_le (hρpsd x) (le_of_eq (hρtr x)) v⟩
  -- expand the quadratic form of D
  have hexp : (star v ⬝ᵥ (((1 / (n : ℝ)) • (F (xs i) - F x')) *ᵥ v)).re
      = (1 / (n : ℝ)) *
        (((2 : ℝ) ^ (gLam Φ lam (xs i) / ν)) *
            ((star v ⬝ᵥ ((Φ (encE N (xs i))) *ᵥ v)).re
              - (star v ⬝ᵥ ((Φ (encE N xstar)) *ᵥ v)).re)
          - ((2 : ℝ) ^ (gLam Φ lam x' / ν)) *
            ((star v ⬝ᵥ ((Φ (encE N x')) *ᵥ v)).re
              - (star v ⬝ᵥ ((Φ (encE N xstar)) *ᵥ v)).re)) := by
    rw [hQsmul, hQsub, hFdef]
    simp only [hQsmul, hQsub]
    simp [Complex.mul_re, Complex.sub_re]
  rw [hexp]
  -- the numeric estimate
  have key : ∀ w a b : ℝ, 0 < w → w ≤ 1 → 0 ≤ a → a ≤ qv → 0 ≤ b → b ≤ qv →
      |w * (a - b)| ≤ qv := by
    intro w a b hw hw' ha ha' hb hb'
    rw [abs_le]
    constructor <;> nlinarith
  have k1 := key _ _ _ (hw0 (xs i)) (hw1 _ (hxs i)) (hq (xs i)).1 (hq (xs i)).2
      (hq xstar).1 (hq xstar).2
  have k2 := key _ _ _ (hw0 x') (hw1 _ hx') (hq x').1 (hq x').2 (hq xstar).1 (hq xstar).2
  have hinv : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  rw [abs_mul, abs_of_pos hinv]
  have hsub : |((2 : ℝ) ^ (gLam Φ lam (xs i) / ν)) *
      ((star v ⬝ᵥ ((Φ (encE N (xs i))) *ᵥ v)).re
        - (star v ⬝ᵥ ((Φ (encE N xstar)) *ᵥ v)).re)
      - ((2 : ℝ) ^ (gLam Φ lam x' / ν)) *
      ((star v ⬝ᵥ ((Φ (encE N x')) *ᵥ v)).re
        - (star v ⬝ᵥ ((Φ (encE N xstar)) *ᵥ v)).re)| ≤ 2 * qv := by
    calc |_| ≤ |((2 : ℝ) ^ (gLam Φ lam (xs i) / ν)) *
          ((star v ⬝ᵥ ((Φ (encE N (xs i))) *ᵥ v)).re
            - (star v ⬝ᵥ ((Φ (encE N xstar)) *ᵥ v)).re)|
        + |((2 : ℝ) ^ (gLam Φ lam x' / ν)) *
          ((star v ⬝ᵥ ((Φ (encE N x')) *ᵥ v)).re
            - (star v ⬝ᵥ ((Φ (encE N xstar)) *ᵥ v)).re)| := abs_sub _ _
      _ ≤ 2 * qv := by linarith
  have hfin : (1 / (n : ℝ)) * (2 * qv) ≤ 3 / (n : ℝ) * qv := by
    have hid : 3 / (n : ℝ) * qv - 1 / (n : ℝ) * (2 * qv) = 1 / (n : ℝ) * qv := by ring
    have hpos : 0 ≤ 1 / (n : ℝ) * qv := mul_nonneg hinv.le hqv0
    linarith
  calc (1 / (n : ℝ)) * |_| ≤ (1 / (n : ℝ)) * (2 * qv) :=
        mul_le_mul_of_nonneg_left hsub hinv.le
    _ ≤ 3 / (n : ℝ) * qv := hfin

end SutterG1

open Matrix SutterCapApprox in
open scoped ComplexOrder in
theorem solution {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (hγ : 0 < gammaM Φ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (hlam : lam ∈ LamBall M (lamRadius M (gammaM Φ)))
    (ν : ℝ) (hν : 0 < ν) (xstar : EncParam N)
    (hxstar : xstar ∈ encR N ∧ ∀ x ∈ encR N, fLam Φ lam x ≤ fLam Φ lam xstar)
    (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → EncParam N) (hxs : ∀ j, xs j ∈ encR N)
    (i : Fin n) (x' : EncParam N) (hx' : x' ∈ encR N) :
    let D := Tn Φ ν lam xstar xs - Tn Φ ν lam xstar (Function.update xs i x')
    (((3 / (n : ℝ)) ^ 2) • (1 : Matrix (Fin M) (Fin M) ℂ) - D * D).PosSemidef :=
  SutterG1.claim_G_1' hN hM Φ hΦ lam ν hν xstar hxstar n hn xs hxs i x' hx'
