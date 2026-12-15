-- Prove2me | solution 1 for WolfAreaLaw.entropy_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:02:07.541693+00:00
-- url     : https://prove2.me/submissions/90abb84c-047c-4e4c-90ae-e5e0199dee99

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy

open scoped Kronecker ComplexOrder
open Matrix

namespace WolfAux

lemma unitary_inv_eq {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U⁻¹ = Uᴴ := by
  have h : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  exact Matrix.inv_eq_right_inv h

lemma unitary_L {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma unitary_R {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

/-- the diagonal complex matrix of a real vector -/
noncomputable def dg {n : Type*} [DecidableEq n] (d : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (d i : ℂ))

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * dg d * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    rw [unitary_L hU, one_mul]
    exact charpoly_diagonal _
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma entropy_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    WolfAreaLaw.entropy A = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold WolfAreaLaw.entropy
  rw [trace_cfc_eq A hH, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.negMulLog]

lemma entropy_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hA : A = U * dg d * Uᴴ) :
    WolfAreaLaw.entropy A = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian dg
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [entropy_eq_sum A hH, sum_eig_eq A U hU d hA hH]

lemma herm_decomp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, ∃ d : n → ℝ, A = U * dg d * Uᴴ :=
  ⟨_, hH.eigenvectorUnitary.2, hH.eigenvalues, hH.spectral_theorem⟩

lemma exp_decomp {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ) (c : ℝ) :
    NormedSpace.exp (((c : ℝ) : ℂ) • (U * dg d * Uᴴ)) = U * dg (fun i => Real.exp (c * d i)) * Uᴴ := by
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, unitary_R hU, unitary_L hU⟩, rfl⟩
  have h1 : ((c : ℝ) : ℂ) • (U * dg d * Uᴴ) = U * dg (fun i => c * d i) * U⁻¹ := by
    rw [unitary_inv_eq hU]
    have : dg (fun i => c * d i) = ((c : ℝ) : ℂ) • dg d := by
      unfold dg; ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, Matrix.exp_conj _ _ hunit, unitary_inv_eq hU]
  unfold dg
  rw [Matrix.exp_diagonal]
  congr 3
  ext i : 1
  simp [Complex.ofReal_exp]
  exact (congrFun Complex.exp_eq_exp_ℂ _).symm

lemma trace_dg_mul {n : Type*} [Fintype n] [DecidableEq n] (h : n → ℝ) (M : Matrix n n ℂ) :
    (dg h * M).trace.re = ∑ k, h k * (M k k).re := by
  unfold dg
  simp [Matrix.trace, Matrix.diagonal_mul, Complex.re_sum]

lemma trace_conj_re {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (h : n → ℝ) (σ : Matrix n n ℂ) :
    ((U * dg h * Uᴴ) * σ).trace.re = ∑ k, h k * ((Uᴴ * σ * U) k k).re := by
  rw [← trace_dg_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

lemma trace_conj {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (σ : Matrix n n ℂ) :
    (Uᴴ * σ * U).trace = σ.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_R hU, Matrix.one_mul]

lemma unitary_row {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (k : n) : ∑ l, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 hW) k) k
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ l, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma unitary_col {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (l : n) : ∑ k, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hW) l) l
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ k, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma diag_conj_re {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (d : n → ℝ) (k : n) :
    ((W * dg d * Wᴴ) k k).re = ∑ l, Complex.normSq (W k l) * d l := by
  unfold dg
  simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (W k l), mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [mul_comm]

lemma peierls_aux {n : Type*} [Fintype n] [DecidableEq n] (B U V : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (lam : n → ℝ)
    (hl : ∀ l, 0 ≤ lam l) (hBd : B = U * dg lam * Uᴴ) :
    ∑ l, Real.negMulLog (lam l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re := by
  set W := Vᴴ * U
  have hW : W ∈ Matrix.unitaryGroup n ℂ := by
    refine Submonoid.mul_mem _ ?_ hU
    have : Vᴴ = star V := rfl
    rw [this]; exact Unitary.star_mem hV
  have hc : ∀ k, ((Vᴴ * B * V) k k).re = ∑ l, Complex.normSq (W k l) * lam l := by
    intro k
    rw [← diag_conj_re]
    congr 2
    rw [hBd]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp_rw [hc]
  have hj : ∀ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l)
      ≤ Real.negMulLog (∑ l, Complex.normSq (W k l) * lam l) := by
    intro k
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun l => Complex.normSq (W k l)) (p := fun l => lam l)
      (fun l _ => Complex.normSq_nonneg _) (unitary_row W hW k)
      (fun l _ => Set.mem_Ici.2 (hl l))
    simpa [smul_eq_mul] using this
  calc ∑ l, Real.negMulLog (lam l)
      = ∑ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, unitary_col W hW l, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hj k

lemma peierls {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (hB : B.PosSemidef)
    (V : Matrix n n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    ∑ l, Real.negMulLog (hB.1.eigenvalues l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re :=
  peierls_aux B _ V (hB.1.eigenvectorUnitary).2 hV _ (hB.eigenvalues_nonneg)
    hB.1.spectral_theorem

lemma conj_back {n : Type*} [Fintype n] [DecidableEq n] (U D : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * (U * D * Uᴴ) * U = D := by
  calc Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [unitary_L hU]; simp

lemma classical_gibbs {n : Type*} [Fintype n] [Nonempty n] (p h : n → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (β : ℝ) :
    ∑ k, Real.negMulLog (p k) ≤ β * ∑ k, p k * h k + Real.log (∑ j, Real.exp (-β * h j)) := by
  set Z := ∑ j, Real.exp (-β * h j) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hq1 : ∑ k, Real.exp (-β * h k) / Z = 1 := by
    rw [← Finset.sum_div, div_self hZ.ne']
  have key : ∀ k, Real.negMulLog (p k) ≤ p k * (β * h k + Real.log Z) + (Real.exp (-β * h k) / Z - p k) := by
    intro k
    set q := Real.exp (-β * h k) / Z with hq
    have hqpos : 0 < q := div_pos (Real.exp_pos _) hZ
    have hlq : Real.log q = -β * h k - Real.log Z := by
      rw [hq, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    rcases (hp k).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hqpos.le]
    · have := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [Real.log_div hqpos.ne' hpos.ne', hlq] at this
      have h2 := mul_le_mul_of_nonneg_left this hpos.le
      have h3 : p k * (q / p k - 1) = q - p k := by field_simp
      rw [Real.negMulLog]
      nlinarith [h2, h3]
  calc ∑ k, Real.negMulLog (p k)
      ≤ ∑ k, (p k * (β * h k + Real.log Z) + (Real.exp (-β * h k) / Z - p k)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = β * ∑ k, p k * h k + Real.log Z := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1, hp1, Finset.mul_sum]
        have : ∑ k, p k * (β * h k + Real.log Z) = β * ∑ k, p k * h k + Real.log Z := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [Finset.mul_sum] at this
        linarith

lemma diag_re_nonneg {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (k : n) : 0 ≤ (M k k).re := by
  have := hM.diag_nonneg (i := k)
  exact (Complex.nonneg_iff.1 this).1

lemma trace_decomp {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    (U * dg d * Uᴴ).trace = ((∑ i, d i : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_L hU, Matrix.one_mul]
  unfold dg
  simp [Matrix.trace]

lemma kron_unitary {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {U : Matrix a a ℂ} {W : Matrix b b ℂ} (hU : U ∈ Matrix.unitaryGroup a ℂ)
    (hW : W ∈ Matrix.unitaryGroup b ℂ) : U ⊗ₖ W ∈ Matrix.unitaryGroup (a × b) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, unitary_L hU, unitary_L hW,
    Matrix.one_kronecker_one]

lemma kron_decomp {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (U : Matrix a a ℂ) (W : Matrix b b ℂ) (x : a → ℝ) (y : b → ℝ) :
    (U * dg x * Uᴴ) ⊗ₖ (W * dg y * Wᴴ) =
      (U ⊗ₖ W) * dg (fun p : a × b => x p.1 * y p.2) * (U ⊗ₖ W)ᴴ := by
  have : dg (fun p : a × b => x p.1 * y p.2) = dg x ⊗ₖ dg y := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases h1 : i = k <;> by_cases h2 : j = l <;>
      simp [dg, Matrix.diagonal_apply, Matrix.kroneckerMap_apply, h1, h2]
  rw [this, Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_kronecker_mul]

lemma entropy_kron {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρA : Matrix a a ℂ) (ρB : Matrix b b ℂ) (hA : QAlgorithms.IsDensityMatrix ρA)
    (hB : QAlgorithms.IsDensityMatrix ρB) :
    WolfAreaLaw.entropy (ρA ⊗ₖ ρB) = WolfAreaLaw.entropy ρA + WolfAreaLaw.entropy ρB := by
  obtain ⟨U, hU, x, hx⟩ := herm_decomp ρA hA.1.isHermitian
  obtain ⟨W, hW, y, hy⟩ := herm_decomp ρB hB.1.isHermitian
  have hsx : ∑ i, x i = 1 := by
    have := hA.2; rw [hx, trace_decomp U hU] at this
    exact_mod_cast this
  have hsy : ∑ i, y i = 1 := by
    have := hB.2; rw [hy, trace_decomp W hW] at this
    exact_mod_cast this
  have h1 : ρA ⊗ₖ ρB = (U ⊗ₖ W) * dg (fun p : a × b => x p.1 * y p.2) * (U ⊗ₖ W)ᴴ := by
    rw [← kron_decomp, ← hx, ← hy]
  rw [entropy_decomp _ _ (kron_unitary hU hW) _ h1, entropy_decomp _ U hU x hx,
    entropy_decomp _ W hW y hy, Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsx, hsy]
  simp [add_comm]

end WolfAux

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρA : Matrix A A ℂ) (ρB : Matrix B B ℂ) (hA : QAlgorithms.IsDensityMatrix ρA)
    (hB : QAlgorithms.IsDensityMatrix ρB) :
    WolfAreaLaw.entropy (ρA ⊗ₖ ρB) = WolfAreaLaw.entropy ρA + WolfAreaLaw.entropy ρB :=
  WolfAux.entropy_kron ρA ρB hA hB
