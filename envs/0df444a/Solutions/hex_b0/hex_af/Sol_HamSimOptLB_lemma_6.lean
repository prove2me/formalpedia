-- Prove2me | solution 1 for HamSimOptLB.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:29:20.965301+00:00
-- url     : https://prove2.me/submissions/c4dc696f-4323-4359-ad8d-40cebc2c8706

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances
import Definitions.hex_d3.hex_8f.Def_HamSimOptLB_SignDistribution
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances
import Theorems.hex_81.hex_81.Thm_HamSimOptLB_lemma_5

set_option autoImplicit false

open HamSimOptLB
open SparseHamSim
open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L9

section Fid
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem traceNorm_herm (Δ : Matrix n n ℂ) (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  unfold traceNorm
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) with hD
  have hspec : Δ = U * D * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsq : Δᴴ * Δ = U * (D * D) * star U := by
    rw [hΔ.eq]
    conv_lhs => rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDD : D * D = Matrix.diagonal (fun i => ((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hD, Matrix.diagonal_mul_diagonal]; congr 1; funext i; simp [sq]
  have hc : (Δᴴ * Δ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    rw [hsq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, hDD,
      Matrix.charpoly_diagonal]
  have h1 := (Matrix.isHermitian_conjTranspose_mul_self Δ).roots_charpoly_eq_eigenvalues
  have hne : ∀ i ∈ (Finset.univ : Finset n),
      (Polynomial.X - Polynomial.C (((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ))) ≠ 0 :=
    fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hc, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)] at h1
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
  have h3 := congrArg (Multiset.map (fun z : ℂ => z.re)) h1
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h3
  have h4 : Multiset.map (fun i => hΔ.eigenvalues i ^ 2) Finset.univ.val =
      Multiset.map (fun i => (Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i) Finset.univ.val := by
    rw [h3]
    congr 1
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 : Multiset.map (fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i))
      Finset.univ.val = Multiset.map Real.sqrt
        (Multiset.map (fun i => (Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  have h6 : Multiset.map (fun i => |hΔ.eigenvalues i|) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map (fun i => hΔ.eigenvalues i ^ 2) Finset.univ.val) := by
    rw [Multiset.map_map]; congr 1; funext i; simp [Function.comp_def, Real.sqrt_sq_eq_abs]
  rw [h5, h6, h4]

/-- Fidelity is controlled by the trace distance: `1 − ⟨ψ|σ|ψ⟩ ≤ ½‖ψψ† − σ‖₁`. -/
theorem fid_le (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (σ : Matrix n n ℂ) (hσH : σ.IsHermitian)
    (hσ1 : σ.trace = 1) :
    1 - ((Matrix.vecMulVec ψ (star ψ) * σ).trace).re ≤ traceDist (Matrix.vecMulVec ψ (star ψ)) σ := by
  set P := Matrix.vecMulVec ψ (star ψ) with hP
  have hPH : P.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star ψ).isHermitian
  set Δ := P - σ with hΔdef
  have hΔ : Δ.IsHermitian := hPH.sub hσH
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hΔ.eigenvalues with hlam
  have hspec : Δ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  -- Tr(P P) = 1
  have hPP : (P * P).trace = 1 := by
    have e : P * P = (star ψ ⬝ᵥ ψ) • P := by
      rw [hP, Matrix.vecMulVec_mul]
      have : star ψ ᵥ* Matrix.vecMulVec ψ (star ψ) = (star ψ ⬝ᵥ ψ) • star ψ := by
        ext j
        simp only [Matrix.vecMul, Matrix.vecMulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      ext x y; simp [Matrix.vecMulVec, mul_left_comm]
    rw [e, hψ, one_smul, hP, Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  have hTrPΔ : (P * Δ).trace = 1 - (P * σ).trace := by
    rw [hΔdef, Matrix.mul_sub, Matrix.trace_sub, hPP]
  set w := star U *ᵥ ψ with hw
  have hsw : star ψ ᵥ* U = star w := by
    rw [hw, Matrix.star_mulVec]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hTr2 : (P * Δ).trace = ∑ i, ((lam i : ℝ) : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : (P * Δ).trace = (star U * P * U * Matrix.diagonal (RCLike.ofReal ∘ lam)).trace := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, hsw]
    simp only [dotProduct, Matrix.vecMul_diagonal, Function.comp_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hw]
    have : star w i * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [show (RCLike.ofReal (lam i) : ℂ) = ((lam i : ℝ) : ℂ) from rfl, ← this]
    ring
  -- Σ ‖w i‖² = 1
  have hw1 : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have h1 : star w ⬝ᵥ w = 1 := by
      rw [← hsw, ← Matrix.dotProduct_mulVec, hw, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hUU,
        Matrix.one_mulVec, hψ]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
  -- Σ λ = 0
  have hlam0 : ∑ i, lam i = 0 := by
    have h1 := hΔ.trace_eq_sum_eigenvalues
    have h2 : Δ.trace = 0 := by
      rw [hΔdef, Matrix.trace_sub, hσ1, hP, Matrix.trace_vecMulVec, dotProduct_comm, hψ, sub_self]
    rw [h2] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, h1]
    rfl
  have htn := traceNorm_herm Δ hΔ
  have hre : (P * Δ).trace.re = ∑ i, lam i * ‖w i‖ ^ 2 := by
    rw [hTr2, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hfinal : ∑ i, lam i * ‖w i‖ ^ 2 ≤ (∑ i, |lam i|) / 2 := by
    have hp1 : ∀ i, ‖w i‖ ^ 2 ≤ 1 := by
      intro i
      rw [← hw1]
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hterm : ∀ i, lam i * ‖w i‖ ^ 2 ≤ (|lam i| + lam i) / 2 := by
      intro i
      have h0 := sq_nonneg (‖w i‖)
      rcases le_or_gt 0 (lam i) with h | h
      · rw [abs_of_nonneg h]; nlinarith [hp1 i]
      · rw [abs_of_neg h]; nlinarith
    calc ∑ i, lam i * ‖w i‖ ^ 2 ≤ ∑ i, (|lam i| + lam i) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i, |lam i|) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hlam0, add_zero]
  unfold traceDist
  rw [← hΔdef, htn]
  have : 1 - (P * σ).trace.re = (P * Δ).trace.re := by rw [hTrPΔ]; simp
  rw [this, hre]
  exact hfinal

end Fid

end L9

namespace L9

section TP
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Tensor product of single-qubit matrices on the register `X`. -/
def tp2 (F : X → Matrix (Fin 2) (Fin 2) ℂ) : Op X := fun y x => ∏ i, F i (y i) (x i)

theorem tp2_mul (F G : X → Matrix (Fin 2) (Fin 2) ℂ) : tp2 F * tp2 G = tp2 (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tp2]
  rw [Fintype.prod_sum (fun i z => F i (y i) z * G i z (x i))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tp2_conjTranspose (F : X → Matrix (Fin 2) (Fin 2) ℂ) : (tp2 F)ᴴ = tp2 (fun i => (F i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tp2, star_prod]

theorem tp2_diag (d : X → Fin 2 → ℂ) :
    tp2 (fun i => Matrix.diagonal (d i)) = Matrix.diagonal (fun x => ∏ i, d i (x i)) := by
  ext y x
  simp only [tp2, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tp2_one : tp2 (fun _ : X => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have := tp2_diag (X := X) (fun _ _ => (1 : ℂ))
  simp only [Matrix.diagonal_one, Finset.prod_const_one] at this
  exact this

end TP

section Diag
variable {X : Type} [Fintype X] [DecidableEq X]

theorem smul_diag (c : ℂ) (d : (X → Fin 2) → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun x => c * d x) := by
  rw [← Matrix.diagonal_smul]; rfl

theorem sum_diag {ι : Type} (s : Finset ι) (d : ι → (X → Fin 2) → ℂ) :
    ∑ i ∈ s, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i ∈ s, d i x) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem evolve_diag (τ : ℝ) (d : (X → Fin 2) → ℂ) :
    evolve τ (Matrix.diagonal d) = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * τ) * d x)) := by
  unfold evolve
  rw [smul_diag, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

end Diag

section States
variable {L : ℕ}

/-- Single-qubit factor of `ψ_s = U_s |+^K 0^{L-K}⟩`. -/
noncomputable def phi (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) : Fin 2 → ℂ := fun b =>
  if j.val < K then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (if b = 1 then Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ))) else 1)
  else (if b = 0 then 1 else 0)

/-- Single-qubit factor of the witness `|+^K 0^{L-K}⟩`. -/
noncomputable def phi0 (K : ℕ) (j : Fin L) : Fin 2 → ℂ := fun b =>
  if j.val < K then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else (if b = 0 then 1 else 0)

noncomputable def psiS (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) : (Fin L → Fin 2) → ℂ :=
  fun x => ∏ j, phi K a j (s j) (x j)

noncomputable def psi0 (K : ℕ) : (Fin L → Fin 2) → ℂ := fun x => ∏ j, phi0 K j (x j)

noncomputable def rho0 (K : ℕ) : Op (Fin L) := Matrix.vecMulVec (psi0 (L := L) K) (star (psi0 K))

theorem sqrt2_inv_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem norm_phi (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) :
    ∑ b, star (phi K a j σ b) * phi K a j σ b = 1 := by
  rw [Fin.sum_univ_two]
  unfold phi
  by_cases hj : j.val < K
  · simp only [if_pos hj, Fin.zero_eq_one_iff, Nat.succ_ne_self, if_false, if_true, mul_one, star_mul']
    have h1 := sqrt2_inv_sq
    have h2 : star (Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ)))) *
        Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have e : star ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) * ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) = 1 / 2 := by
      rw [mul_comm]; exact h1
    have key : ∀ (u e : ℂ), star u * u = 1 / 2 → star e * e = 1 →
        star u * u + star u * star e * (u * e) = 1 := by
      intro u e hu he
      linear_combination (1 + star e * e) * hu + (1 / 2 : ℂ) * he
    exact key _ _ e h2
  · simp [if_neg hj]

theorem norm_phi0 (K : ℕ) (j : Fin L) : ∑ b, star (phi0 K j b) * phi0 K j b = 1 := by
  rw [Fin.sum_univ_two]
  unfold phi0
  by_cases hj : j.val < K
  · simp only [if_pos hj]
    have := sqrt2_inv_sq
    rw [mul_comm] at this
    rw [this]; norm_num
  · simp [if_neg hj]

theorem unit_of_prod (f : Fin L → Fin 2 → ℂ) (hf : ∀ j, ∑ b, star (f j b) * f j b = 1) :
    star (fun x : Fin L → Fin 2 => ∏ j, f j (x j)) ⬝ᵥ (fun x => ∏ j, f j (x j)) = 1 := by
  simp only [dotProduct, Pi.star_apply, star_prod]
  rw [show (∑ x : Fin L → Fin 2, (∏ j, star (f j (x j))) * ∏ j, f j (x j)) =
      ∑ x : Fin L → Fin 2, ∏ j, (star (f j (x j)) * f j (x j)) by
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun j b => star (f j b) * f j b)]
  exact Finset.prod_eq_one (fun j _ => hf j)

theorem psiS_unit (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) : star (psiS K a s) ⬝ᵥ psiS K a s = 1 :=
  unit_of_prod (fun j => phi K a j (s j)) (fun j => norm_phi K a j (s j))

theorem psi0_unit (K : ℕ) : star (psi0 (L := L) K) ⬝ᵥ psi0 K = 1 :=
  unit_of_prod (fun j => phi0 K j) (fun j => norm_phi0 K j)

theorem rho0_density (K : ℕ) : IsDensity (rho0 (L := L) K) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  unfold rho0
  rw [Matrix.trace_vecMulVec, dotProduct_comm, psi0_unit]

end States

end L9

namespace L9

section Evol
variable {L : ℕ}

noncomputable def ind1 (j : Fin L) (x : Fin L → Fin 2) : ℂ := if x j = 1 then 1 else 0

theorem U1q_diag (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    U1q a s = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) *
      ∑ j, ((((s j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 j x)) := by
  unfold U1q H1q
  have : ∀ j : Fin L, proj1 j = Matrix.diagonal (ind1 j) := fun j => rfl
  simp_rw [this, smul_diag]
  rw [sum_diag, evolve_diag]

theorem U1q_mulVec_psi0 (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    U1q a s *ᵥ psi0 K = psiS K a s := by
  ext x
  rw [U1q_diag, Matrix.mulVec_diagonal]
  unfold psi0 psiS
  rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold ind1 phi0 phi
  by_cases hj : j.val < K
  · simp only [if_pos hj]
    by_cases hx : x j = 1
    · simp only [if_pos hx, mul_one, Complex.ofReal_one]
      rw [mul_comm]
      congr 2
      ring
    · simp only [if_neg hx, mul_zero, Complex.exp_zero, one_mul, mul_one]
  · simp only [if_neg hj]
    by_cases hx : x j = 0
    · have hx1 : ¬ x j = 1 := by rw [hx]; decide
      simp [hx, hx1]
    · simp [hx]

theorem conjBy_rho0 (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    conjBy (U1q a s) (rho0 K) = Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) := by
  unfold conjBy rho0
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, U1q_mulVec_psi0, ← Matrix.star_mulVec, U1q_mulVec_psi0]

end Evol

section Weights
variable {L : ℕ}

/-- Cylinder factor of a partial assignment coordinate. -/
def cylF (o : Option ℤˣ) (σ : ℤˣ) : ℂ := o.elim 1 (fun τ => if σ = τ then 1 else 0)

/-- The weight `P(s) · [s ∈ cyl(v)]`, as a complex number. -/
noncomputable def wC (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (s : Fin L → ℤˣ) : ℂ :=
  ((signDist a ϵ K s : ℝ) : ℂ) * ∏ j, cylF (v j) (s j)

/-- The single-qubit factor of the averaged state on a cylinder. -/
noncomputable def mfac (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (j : Fin L) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if j.val < K ∧ v j = none then
    (1 / 2 : ℂ) • ∑ σ : ℤˣ, Matrix.vecMulVec (phi K a j σ) (star (phi K a j σ))
  else Matrix.vecMulVec (phi K a j ((v j).getD 1)) (star (phi K a j ((v j).getD 1)))

theorem phi_tail (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (hj : ¬ j.val < K) (σ τ : ℤˣ) :
    phi K a j σ = phi K a j τ := by
  funext b; unfold phi; simp only [if_neg hj]

theorem sum_half : ∑ _σ : ℤˣ, (1 / 2 : ℂ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_units_int]; norm_num

theorem factor_id (K : ℕ) (a : Fin L → ℝ) (ϵ : ℝ) (v : Fin L → Option ℤˣ) (ν : ℤˣ) (j : Fin L) (b b' : Fin 2) :
    ∑ σ : ℤˣ, ((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ *
        (phi K a j σ b * star (phi K a j σ b')) =
      (∑ σ : ℤˣ, ((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ) * mfac K a v j b b' := by
  by_cases hfree : j.val < K ∧ v j = none
  · have hb : ∀ σ, ((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) = 1 / 2 := by
      intro σ; unfold biasedSignProb; rw [if_pos hfree.1]; push_cast; ring
    have hc : ∀ σ, cylF (v j) σ = 1 := by intro σ; unfold cylF; rw [hfree.2]; rfl
    simp only [hb, hc, mul_one]
    rw [sum_half, one_mul]
    unfold mfac
    rw [if_pos hfree, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    rfl
  · unfold mfac
    rw [if_neg hfree]
    rcases hv : v j with _ | τ
    · -- tail coordinate, free
      have hj : ¬ j.val < K := fun h => hfree ⟨h, hv⟩
      have hc : ∀ σ, cylF none σ = 1 := fun σ => rfl
      simp only [hc, mul_one, Option.getD_none]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [phi_tail K a j hj σ 1, Matrix.vecMulVec_apply, Pi.star_apply]
    · have hc : ∀ σ, cylF (some τ) σ = if σ = τ then 1 else 0 := fun σ => rfl
      simp only [hc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Option.getD_some]
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ τ), if_pos (Finset.mem_univ τ),
        Matrix.vecMulVec_apply, Pi.star_apply]

theorem sum_prod_units (F : Fin L → ℤˣ → ℂ) :
    ∑ s : Fin L → ℤˣ, ∏ j, F j (s j) = ∏ j, ∑ σ, F j σ :=
  (Fintype.prod_sum F).symm

theorem signDist_eq (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    ((signDist a ϵ K s : ℝ) : ℂ) = (1 / 2 : ℂ) * ((∏ j, ((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ)) +
      ∏ j, ((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ)) := by
  unfold signDist; push_cast; ring

theorem sumW (K : ℕ) (a : Fin L → ℝ) (ϵ : ℝ) (v : Fin L → Option ℤˣ) :
    ∑ s, wC a ϵ K v s • Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) =
      (∑ s, wC a ϵ K v s) • tp2 (mfac K a v) := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, psiS, star_prod, tp2]
  unfold wC
  simp_rw [signDist_eq]
  have e1 : ∀ s : Fin L → ℤˣ, (1 / 2 : ℂ) * ((∏ j, ((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ)) +
      ∏ j, ((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ)) * (∏ j, cylF (v j) (s j)) *
      ((∏ j, phi K a j (s j) (x j)) * ∏ j, star (phi K a j (s j) (y j))) =
      (1 / 2 : ℂ) * ((∏ j, (((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ) * cylF (v j) (s j) *
          (phi K a j (s j) (x j) * star (phi K a j (s j) (y j))))) +
        ∏ j, (((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ) * cylF (v j) (s j) *
          (phi K a j (s j) (x j) * star (phi K a j (s j) (y j))))) := by
    intro s
    simp only [Finset.prod_mul_distrib]
    ring
  have e2 : ∀ s : Fin L → ℤˣ, (1 / 2 : ℂ) * ((∏ j, ((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ)) +
      ∏ j, ((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ)) * (∏ j, cylF (v j) (s j)) =
      (1 / 2 : ℂ) * ((∏ j, (((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ) * cylF (v j) (s j))) +
        ∏ j, (((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ) * cylF (v j) (s j))) := by
    intro s
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [e1, e2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hp : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (((biasedSignProb a ϵ K ν j (s j) : ℝ) : ℂ) * cylF (v j) (s j) *
      (phi K a j (s j) (x j) * star (phi K a j (s j) (y j)))) =
      ∏ j, ∑ σ : ℤˣ, (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ *
        (phi K a j σ (x j) * star (phi K a j σ (y j)))) := fun ν =>
    (Fintype.prod_sum (fun j σ => (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ *
        (phi K a j σ (x j) * star (phi K a j σ (y j)))))).symm
  have hq : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (((biasedSignProb a ϵ K ν j (s j) : ℝ) : ℂ) * cylF (v j) (s j)) =
      ∏ j, ∑ σ : ℤˣ, (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ) := fun ν =>
    (Fintype.prod_sum (fun j σ => (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ))).symm
  rw [hp 1, hp (-1), hq 1, hq (-1)]
  simp_rw [factor_id K a ϵ v]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

end Weights

end L9

namespace L9

section Bound
variable {L : ℕ}

theorem sum_units {M : Type} [AddCommMonoid M] (f : ℤˣ → M) : ∑ σ : ℤˣ, f σ = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl]
  simp

theorem dec_rank1 (α : Fin 2 → ℂ) (hα : ∑ b, star (α b) * α b = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      Matrix.vecMulVec α (star α) = U * Matrix.diagonal (fun b => (d b : ℂ)) * Uᴴ ∧ U * Uᴴ = 1 ∧
      ∀ b, 0 ≤ d b ∧ d b ≤ 1 := by
  rw [Fin.sum_univ_two] at hα
  refine ⟨!![α 0, -star (α 1); α 1, star (α 0)], ![1, 0], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.vecMulVec_apply, Pi.star_apply, Fin.isValue] <;>
      simp
  · simp only [Complex.star_def] at hα ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Matrix.one_apply_eq] <;>
      simp [Complex.star_def] <;>
      first
      | linear_combination hα
      | ring1
  · intro b; fin_cases b <;> simp

theorem dec_avg (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      !![(1 / 2 : ℂ), (c : ℂ) / 2; (c : ℂ) / 2, 1 / 2] = U * Matrix.diagonal (fun b => (d b : ℂ)) * Uᴴ ∧
      U * Uᴴ = 1 ∧ ∀ b, 0 ≤ d b ∧ d b ≤ (1 + c) / 2 := by
  obtain ⟨r, hrs, hrr'⟩ : ∃ r : ℂ, (starRingEnd ℂ) r = r ∧ r * r = 1 / 2 := by
    refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ?_, ?_⟩
    · rw [map_inv₀, Complex.conj_ofReal]
    · have h := sqrt2_inv_sq
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal] at h
      exact h
  refine ⟨!![r, r; r, -r], ![(1 + c) / 2, (1 - c) / 2], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue] <;>
      simp [Complex.star_def, hrs] <;> push_cast <;>
      first
      | linear_combination (-1 : ℂ) * hrr'
      | linear_combination (-(c : ℂ)) * hrr'
      | linear_combination (1 : ℂ) * hrr'
      | linear_combination (c : ℂ) * hrr'
      | ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Matrix.one_apply_eq] <;>
      simp [Complex.star_def, hrs] <;>
      first
      | linear_combination 2 * hrr'
      | linear_combination (-2 : ℂ) * hrr'
      | ring
  · intro b; fin_cases b <;> simp <;> first | (constructor <;> linarith) | linarith

end Bound

end L9

namespace L9

section Leaf
variable {L : ℕ}

theorem conj_exp_neg_I (x : ℝ) : star (Complex.exp (-(Complex.I * (x : ℂ)))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

theorem two_cos (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) = 2 * ((Real.cos x : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have e1 : (x : ℂ) * Complex.I = Complex.I * x := mul_comm _ _
  have e2 : -(x : ℂ) * Complex.I = -(Complex.I * x) := by ring
  rw [e1, e2]; ring

noncomputable def Eσ (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) : ℂ :=
  Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ)))

theorem vmv_head (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (hj : j.val < K) (σ : ℤˣ) :
    Matrix.vecMulVec (phi K a j σ) (star (phi K a j σ)) =
      !![(1 / 2 : ℂ), (1 / 2) * star (Eσ a j σ); (1 / 2) * Eσ a j σ, 1 / 2] := by
  have hE : Eσ a j σ * star (Eσ a j σ) = 1 := by
    unfold Eσ
    rw [conj_exp_neg_I, ← Complex.exp_add]; simp
  have hr' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hE' : Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ))))) = 1 := by
    have := hE
    unfold Eσ at this
    push_cast at this
    exact this
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.vecMulVec_apply, phi, hj, Eσ] <;>
    first
    | linear_combination hr'
    | linear_combination ((starRingEnd ℂ) (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))))) * hr'
    | linear_combination (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ))))) * hr'
    | linear_combination (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))))) * hr' +
        (2⁻¹ : ℂ) * hE'

theorem conj_exp_I (x : ℝ) : star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

theorem mfac_free (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (j : Fin L) (hfree : j.val < K ∧ v j = none) :
    mfac K a v j = !![(1 / 2 : ℂ), ((Real.cos (a j) : ℝ) : ℂ) / 2; ((Real.cos (a j) : ℝ) : ℂ) / 2, 1 / 2] := by
  unfold mfac
  rw [if_pos hfree, sum_units, vmv_head K a j hfree.1, vmv_head K a j hfree.1]
  have h1 : Eσ a j 1 = Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) := by unfold Eσ; simp
  have h2 : Eσ a j (-1) = Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) := by unfold Eσ; simp
  have hs1 : star (Eσ a j 1) = Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) := by rw [h1, conj_exp_neg_I]
  have hs2 : star (Eσ a j (-1)) = Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) := by rw [h2, conj_exp_I]
  have hc := two_cos (a j)
  rw [hs1, hs2, h1, h2]
  set e := Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) with he
  set f := Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) with hf
  set co := ((Real.cos (a j) : ℝ) : ℂ) with hco
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, smul_eq_mul,
      Fin.mk_zero, Fin.mk_one, Matrix.head_cons, Fin.zero_eta] <;>
    first
    | ring1
    | linear_combination (1 / 4 : ℂ) * hc

/-- The eigenvalue bound of the single-qubit factor. -/
noncomputable def cb (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (j : Fin L) : ℝ :=
  if j.val < K ∧ v j = none then (1 + Real.cos (a j)) / 2 else 1

theorem mfac_dec (K : ℕ) (a : Fin L → ℝ) (ha : ∀ j, 0 ≤ Real.cos (a j)) (v : Fin L → Option ℤˣ) (j : Fin L) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      mfac K a v j = U * Matrix.diagonal (fun b => (d b : ℂ)) * Uᴴ ∧ U * Uᴴ = 1 ∧
      ∀ b, 0 ≤ d b ∧ d b ≤ cb K a v j := by
  by_cases hfree : j.val < K ∧ v j = none
  · obtain ⟨U, d, h1, h2, h3⟩ := dec_avg (Real.cos (a j)) (ha j) (Real.cos_le_one _)
    refine ⟨U, d, ?_, h2, ?_⟩
    · rw [mfac_free K a v j hfree, h1]
    · intro b; unfold cb; rw [if_pos hfree]; exact h3 b
  · obtain ⟨U, d, h1, h2, h3⟩ := dec_rank1 (phi K a j ((v j).getD 1)) (norm_phi K a j _)
    refine ⟨U, d, ?_, h2, ?_⟩
    · unfold mfac; rw [if_neg hfree]; exact h1
    · intro b; unfold cb; rw [if_neg hfree]; exact h3 b

end Leaf

end L9

namespace L9

section LeafBound
variable {L : ℕ}

theorem trace_bound (F U : Fin L → Matrix (Fin 2) (Fin 2) ℂ) (d : Fin L → Fin 2 → ℝ) (c : Fin L → ℝ)
    (hF : ∀ j, F j = U j * Matrix.diagonal (fun b => (d j b : ℂ)) * (U j)ᴴ) (hU : ∀ j, U j * (U j)ᴴ = 1)
    (hd : ∀ j b, 0 ≤ d j b ∧ d j b ≤ c j) (X : Op (Fin L)) (hX : X.PosSemidef) (hX1 : X.trace = 1) :
    (tp2 F * X).trace.re ≤ ∏ j, c j := by
  set V := tp2 U with hV
  set D := tp2 (fun j => Matrix.diagonal (fun b => (d j b : ℂ))) with hDdef
  have hFV : tp2 F = V * D * Vᴴ := by
    rw [show F = fun j => U j * Matrix.diagonal (fun b => (d j b : ℂ)) * (U j)ᴴ from funext hF]
    rw [← tp2_mul, ← tp2_mul, hV, tp2_conjTranspose]
  have hVV : V * Vᴴ = 1 := by
    rw [hV, tp2_conjTranspose, tp2_mul]; simp_rw [hU]; exact tp2_one
  have hD : D = Matrix.diagonal (fun x => ∏ j, ((d j (x j) : ℝ) : ℂ)) := tp2_diag _
  set Y := Vᴴ * X * V with hYdef
  have hY : Y.PosSemidef := hX.conjTranspose_mul_mul_same V
  have htr : (tp2 F * X).trace = (D * Y).trace := by
    rw [hFV, hYdef]
    rw [show V * D * Vᴴ * X = V * (D * Vᴴ * X) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hYtr : Y.trace = 1 := by
    rw [hYdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, hX1]
  rw [htr, hD]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [Complex.re_sum]
  have hYre : ∑ x, (Y x x).re = 1 := by
    have := congrArg Complex.re hYtr
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] at this
    exact this
  have hYnn : ∀ x, 0 ≤ (Y x x).re := fun x => (Complex.nonneg_iff.mp (hY.diag_nonneg (i := x))).1
  have hc0 : ∀ x : Fin L → Fin 2, ∏ j, d j (x j) ≤ ∏ j, c j := fun x =>
    Finset.prod_le_prod (fun j _ => (hd j (x j)).1) (fun j _ => (hd j (x j)).2)
  calc ∑ x, ((∏ j, ((d j (x j) : ℝ) : ℂ)) * Y x x).re
      = ∑ x, (∏ j, d j (x j)) * (Y x x).re := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Complex.ofReal_prod, Complex.re_ofReal_mul]
    _ ≤ ∑ x, (∏ j, c j) * (Y x x).re :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hc0 x) (hYnn x))
    _ = ∏ j, c j := by rw [← Finset.mul_sum, hYre, mul_one]

theorem apply_density (Φ : KrausChannel (Fin L)) (ρ : Op (Fin L)) (hρ : IsDensity ρ) :
    (Φ.apply ρ).PosSemidef ∧ (Φ.apply ρ).trace = 1 := by
  refine ⟨?_, ?_⟩
  · unfold KrausChannel.apply
    exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (Φ.K i))
  · unfold KrausChannel.apply
    rw [Matrix.trace_sum]
    have : ∀ i, (Φ.K i * ρ * (Φ.K i)ᴴ).trace = ((Φ.K i)ᴴ * Φ.K i * ρ).trace := by
      intro i
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, Φ.trace_preserving, Matrix.one_mul, hρ.2]

/-- Real cylinder factor. -/
def cylR (o : Option ℤˣ) (σ : ℤˣ) : ℝ := o.elim 1 (fun τ => if σ = τ then 1 else 0)

theorem cylF_eq (o : Option ℤˣ) (σ : ℤˣ) : cylF o σ = ((cylR o σ : ℝ) : ℂ) := by
  cases o with
  | none => simp [cylF, cylR]
  | some τ => by_cases h : σ = τ <;> simp [cylF, cylR, h]

/-- Real weight `P(s) [s ∈ cyl(v)]`. -/
noncomputable def wR (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (s : Fin L → ℤˣ) : ℝ :=
  signDist a ϵ K s * ∏ j, cylR (v j) (s j)

theorem wC_eq (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (s : Fin L → ℤˣ) :
    wC a ϵ K v s = ((wR a ϵ K v s : ℝ) : ℂ) := by
  unfold wC wR
  simp_rw [cylF_eq]
  push_cast; rfl

theorem leaf_bound (K : ℕ) (a : Fin L → ℝ) (ha : ∀ j, 0 ≤ Real.cos (a j)) (ϵ : ℝ) (v : Fin L → Option ℤˣ)
    (hw : ∀ s, 0 ≤ wR a ϵ K v s) (X : Op (Fin L)) (hX : X.PosSemidef) (hX1 : X.trace = 1) :
    ∑ s, wR a ϵ K v s * (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * X).trace.re ≤
      (∑ s, wR a ϵ K v s) * ∏ j, cb K a v j := by
  have h1 : ∑ s, wR a ϵ K v s * (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * X).trace.re =
      ((∑ s, wC a ϵ K v s • Matrix.vecMulVec (psiS K a s) (star (psiS K a s))) * X).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, wC_eq, Complex.re_ofReal_mul]
  rw [h1, sumW, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hsum : ∑ s, wC a ϵ K v s = ((∑ s, wR a ϵ K v s : ℝ) : ℂ) := by
    simp_rw [wC_eq]; push_cast; rfl
  rw [hsum, Complex.re_ofReal_mul]
  choose U d hdec using (fun j => mfac_dec K a ha v j)
  have hb := trace_bound (mfac K a v) U d (cb K a v) (fun j => (hdec j).1) (fun j => (hdec j).2.1)
    (fun j b => (hdec j).2.2 b) X hX hX1
  exact mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg (fun s _ => hw s))

end LeafBound

end L9

namespace L9

section Tree
variable {L : ℕ}

/-- The set of indices queried along the run of a decision tree on the signs `s`. -/
def qset {C : Type} : QTree (Fin L) ℤˣ C → (Fin L → ℤˣ) → Finset (Fin L)
  | .leaf _, _ => ∅
  | .query i next, s => insert i (qset (next (s i)) s)

noncomputable def Bv (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (Q : Finset (Fin L)) : ℝ :=
  ∏ j, (if j.val < K ∧ v j = none ∧ j ∉ Q then (1 + Real.cos (a j)) / 2 else 1)

noncomputable def fidT (K : ℕ) (a : Fin L → ℝ) (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L)))
    (s : Fin L → ℤˣ) : ℝ :=
  (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * (T.run (signOracle s)).apply (rho0 K)).trace.re

theorem Bv_empty (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) : Bv K a v ∅ = ∏ j, cb K a v j := by
  unfold Bv cb
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp

theorem signBias_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) :
    0 ≤ signBias a ϵ K ∧ signBias a ϵ K ≤ 1 / 2 := by
  unfold signBias
  have hlam0 : 0 ≤ tailMass a K := Finset.sum_nonneg (fun i _ => (ha i).le)
  split_ifs with h
  · norm_num
  · refine ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩

theorem biased_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L) (σ : ℤˣ) :
    0 ≤ biasedSignProb a ϵ K ν i σ := by
  unfold biasedSignProb
  split_ifs
  · norm_num
  · obtain ⟨h0, h1⟩ := signBias_nonneg a ha ϵ K
    rcases Int.units_eq_one_or (ν * σ) with h | h <;> rw [h] <;> simp <;> linarith

theorem signDist_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    0 ≤ signDist a ϵ K s := by
  unfold signDist
  have h1 : 0 ≤ ∏ i, biasedSignProb a ϵ K 1 i (s i) := Finset.prod_nonneg (fun i _ => biased_nonneg a ha ϵ K _ i _)
  have h2 : 0 ≤ ∏ i, biasedSignProb a ϵ K (-1) i (s i) := Finset.prod_nonneg (fun i _ => biased_nonneg a ha ϵ K _ i _)
  positivity

theorem cylR_nonneg (o : Option ℤˣ) (σ : ℤˣ) : 0 ≤ cylR o σ := by
  cases o with
  | none => simp [cylR]
  | some τ => unfold cylR; simp only [Option.elim]; split_ifs <;> norm_num

theorem wR_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ)
    (s : Fin L → ℤˣ) : 0 ≤ wR a ϵ K v s :=
  mul_nonneg (signDist_nonneg a ha ϵ K s) (Finset.prod_nonneg (fun j _ => cylR_nonneg _ _))

theorem wR_split (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ)
    (hv : v i = none ∨ v i = some σ) (s : Fin L → ℤˣ) :
    wR a ϵ K v s * (if s i = σ then 1 else 0) = wR a ϵ K (Function.update v i (some σ)) s := by
  unfold wR
  rw [mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => cylR (Function.update v i (some σ) j) (s j)) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, cylR (Function.update v i (some σ) j) (s j) =
      ∏ j ∈ Finset.univ.erase i, cylR (v j) (s j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  rcases hv with h | h
  · rw [h]; by_cases hs : s i = σ <;> simp [cylR, hs]
  · rw [h]; by_cases hs : s i = σ <;> simp [cylR, hs]

theorem wR_zero (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ τ : ℤˣ)
    (hv : v i = some τ) (hne : τ ≠ σ) (s : Fin L → ℤˣ) :
    wR a ϵ K v s * (if s i = σ then 1 else 0) = 0 := by
  by_cases hs : s i = σ
  · rw [if_pos hs, mul_one]
    unfold wR
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hv]; simp [cylR, hs, Ne.symm hne]
  · rw [if_neg hs, mul_zero]

theorem Bv_update (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ) (Q : Finset (Fin L)) :
    Bv K a (Function.update v i (some σ)) Q = Bv K a v (insert i Q) := by
  unfold Bv
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne hji]
    simp [Finset.mem_insert, hji]

theorem wR_update_zero (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ)
    (s : Fin L → ℤˣ) (hs : s i ≠ σ) : wR a ϵ K (Function.update v i (some σ)) s = 0 := by
  unfold wR
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Function.update_self]; simp [cylR, hs]

end Tree

end L9

namespace L9

section TreeInd
variable {L : ℕ}

theorem tree_bound (K : ℕ) (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (hcos : ∀ j, 0 ≤ Real.cos (a j)) (ϵ : ℝ)
    (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L))) :
    ∀ v : Fin L → Option ℤˣ,
      ∑ s, wR a ϵ K v s * fidT K a T s ≤ ∑ s, wR a ϵ K v s * Bv K a v (qset T s) := by
  induction T with
  | leaf Φ =>
    intro v
    have hX := apply_density Φ (rho0 K) (rho0_density K)
    have h := leaf_bound K a hcos ϵ v (wR_nonneg a hpos ϵ K v) _ hX.1 hX.2
    have e1 : ∀ s, fidT K a (QTree.leaf Φ) s =
        (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * Φ.apply (rho0 K)).trace.re := fun s => rfl
    have e2 : ∀ s, qset (QTree.leaf (I := Fin L) (A := ℤˣ) Φ) s = ∅ := fun s => rfl
    simp_rw [e1, e2, Bv_empty]
    rw [← Finset.sum_mul]
    exact h
  | query i next ih =>
    intro v
    have e1 : ∀ s, wR a ϵ K v s * fidT K a (QTree.query i next) s =
        ∑ σ : ℤˣ, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * fidT K a (next σ) s := by
      intro s
      have : fidT K a (QTree.query i next) s = fidT K a (next (s i)) s := rfl
      rw [this]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have e2 : ∀ s, wR a ϵ K v s * Bv K a v (qset (QTree.query i next) s) =
        ∑ σ : ℤˣ, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * Bv K a v (qset (QTree.query i next) s) := by
      intro s
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp_rw [e1, e2]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro σ _
    by_cases hv : v i = none ∨ v i = some σ
    · simp_rw [wR_split a ϵ K v i σ hv]
      refine le_trans (ih σ (Function.update v i (some σ))) (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hs : s i = σ
      · have hq : qset (QTree.query i next) s = insert i (qset (next σ) s) := by
          show insert i (qset (next (s i)) s) = _
          rw [hs]
        rw [hq, Bv_update]
      · rw [wR_update_zero a ϵ K v i σ s hs, zero_mul, zero_mul]
    · obtain ⟨τ, hτ⟩ : ∃ τ, v i = some τ := by
        cases h : v i with
        | none => exact absurd (Or.inl h) hv
        | some τ => exact ⟨τ, rfl⟩
      have hne : τ ≠ σ := by
        intro h; apply hv; right; rw [hτ, h]
      simp_rw [wR_zero a ϵ K v i σ τ hτ hne, zero_mul]
      exact le_refl _

end TreeInd

end L9

namespace L9

section Assembly
variable {L : ℕ}

theorem sum_biased (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L) :
    ∑ σ : ℤˣ, biasedSignProb a ϵ K ν i σ = 1 := by
  rw [sum_units]
  unfold biasedSignProb
  split_ifs
  · norm_num
  · rcases Int.units_eq_one_or ν with h | h <;> subst h <;> simp <;> ring

theorem signDist_sum (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) : ∑ s, signDist a ϵ K s = 1 := by
  unfold signDist
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ i, biasedSignProb a ϵ K ν i (s i) = 1 := by
    intro ν
    rw [← Fintype.prod_sum (fun i σ => biasedSignProb a ϵ K ν i σ)]
    exact Finset.prod_eq_one (fun i _ => sum_biased a ϵ K ν i)
  rw [h 1, h (-1)]; norm_num

theorem wR_none (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    wR a ϵ K (fun _ => none) s = signDist a ϵ K s := by
  unfold wR; simp [cylR]

theorem output_props (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)) (O : Fin L → ℤˣ) (ρ : Op (Fin L))
    (hρ : IsDensity ρ) : (alg.output O ρ).IsHermitian ∧ (alg.output O ρ).trace = 1 := by
  unfold QueryAlgorithm.output
  have hpsd : ∀ r, (((alg.p r : ℝ) : ℂ) • ((alg.tree r).run O).apply ρ).PosSemidef := by
    intro r
    have h := (apply_density ((alg.tree r).run O) ρ hρ).1
    have hp : (0 : ℂ) ≤ ((alg.p r : ℝ) : ℂ) := by exact_mod_cast alg.nonneg r
    exact h.smul hp
  refine ⟨(Matrix.posSemidef_sum _ (fun r _ => hpsd r)).isHermitian, ?_⟩
  rw [Matrix.trace_sum]
  have : ∀ r, (((alg.p r : ℝ) : ℂ) • ((alg.tree r).run O).apply ρ).trace = ((alg.p r : ℝ) : ℂ) := by
    intro r
    rw [Matrix.trace_smul, (apply_density ((alg.tree r).run O) ρ hρ).2, smul_eq_mul, mul_one]
  simp_rw [this]
  rw [← Complex.ofReal_sum, alg.sum_eq_one, Complex.ofReal_one]

theorem output_fid (K : ℕ) (a : Fin L → ℝ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)) (s : Fin L → ℤˣ) :
    (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * alg.output (signOracle s) (rho0 K)).trace.re =
      ∑ r, alg.p r * fidT K a (alg.tree r) s := by
  unfold QueryAlgorithm.output
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem qset_card {C : Type} (T : QTree (Fin L) ℤˣ C) (s : Fin L → ℤˣ) :
    ∀ Q, T.DepthLE Q → (qset T s).card ≤ Q := by
  induction T with
  | leaf c => intro Q _; simp [qset]
  | query i next ih =>
    intro Q hQ
    cases Q with
    | zero => exact hQ.elim
    | succ Q =>
      show (insert i (qset (next (s i)) s)).card ≤ Q + 1
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (s i) Q (hQ (s i))))

theorem head_card (K : ℕ) (hK : K ≤ L) : (Finset.univ.filter (fun j : Fin L => j.val < K)).card = K := by
  have : (Finset.univ.filter (fun j : Fin L => j.val < K)).map Fin.valEmbedding = Finset.range K := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

theorem head_split (K : ℕ) (hK : K ≤ L) (Q : Finset (Fin L)) :
    K ≤ Q.card + (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∉ Q)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin L => j.val < K))
    (fun j => j ∈ Q)
  rw [head_card K hK, Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∈ Q)).card ≤ Q.card :=
    Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2.2)
  omega

theorem pow_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    (1 - x) ^ d ≤ 1 - min 1 (d * x) / 2 := by
  have h1 : 1 + d * x ≤ (1 + x) ^ d := one_add_mul_le_pow (by linarith) d
  have h2 : (1 - x) ^ d * (1 + x) ^ d ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
  have hy : 0 ≤ (d : ℝ) * x := by positivity
  have h4 : (1 - x) ^ d * (1 + d * x) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1 h3) h2
  rcases le_or_gt ((d : ℝ) * x) 1 with h | h
  · rw [min_eq_right h]
    nlinarith
  · rw [min_eq_left h.le]
    nlinarith

end Assembly

end L9

namespace L8
open L9

section GHZ
variable {L : ℕ}

def tvec (K : ℕ) : Fin L → Fin 2 := fun j => if K ≤ j.val then 1 else 0

noncomputable def theta (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) : ℝ :=
  ∑ j, (if K ≤ j.val then (((s j : ℤ) : ℝ) * a j) else 0)

noncomputable def rr : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

noncomputable def ghz (K : ℕ) : (Fin L → Fin 2) → ℂ :=
  rr • (Pi.single 0 1 + (1 : ℂ) • Pi.single (tvec K) 1)

noncomputable def psiG (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) : (Fin L → Fin 2) → ℂ :=
  rr • (Pi.single 0 1 + Complex.exp (-(Complex.I * (theta a K s : ℂ))) • Pi.single (tvec K) 1)

theorem tvec_ne (K : ℕ) (hK : K < L) : tvec (L := L) K ≠ 0 := by
  intro h
  have := congrFun h ⟨K, hK⟩
  simp [tvec] at this

theorem rr_sq : star rr * rr = 1 / 2 := by
  have := sqrt2_inv_sq; rw [mul_comm] at this; exact this

theorem two_point {X : Type} [Fintype X] [DecidableEq X] (p q : X) (c d : ℂ) (σ : Matrix X X ℂ) :
    (Matrix.vecMulVec (c • (Pi.single p 1 + d • Pi.single q 1))
        (star (c • (Pi.single p 1 + d • Pi.single q 1))) * σ).trace
      = star c * c * (σ p p + star d * σ q p + d * σ p q + star d * d * σ q q) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  simp [Matrix.add_vecMul, Matrix.smul_vecMul, dotProduct_add, add_dotProduct, star_smul]
  ring

theorem two_point_unit {X : Type} [Fintype X] [DecidableEq X] (p q : X) (hpq : p ≠ q) (c d : ℂ) :
    star (c • (Pi.single p 1 + d • Pi.single q 1)) ⬝ᵥ (c • (Pi.single p 1 + d • Pi.single q 1)) =
      star c * c * (1 + star d * d) := by
  have h := two_point p q c d (1 : Matrix X X ℂ)
  rw [Matrix.mul_one, Matrix.trace_vecMulVec, dotProduct_comm] at h
  rw [h]
  simp [Matrix.one_apply, hpq, Ne.symm hpq]

theorem U1q_mulVec_ghz (a : Fin L → ℝ) (K : ℕ) (hK : K < L) (s : Fin L → ℤˣ) :
    U1q a s *ᵥ ghz K = psiG a K s := by
  have hT := tvec_ne (L := L) K hK
  ext x
  rw [U1q_diag, Matrix.mulVec_diagonal]
  unfold ghz psiG
  simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, one_mul]
  by_cases hx0 : x = 0
  · subst hx0
    have : ∀ j : Fin L, ind1 j (0 : Fin L → Fin 2) = 0 := fun j => by simp [ind1]
    simp [this, Ne.symm hT]
  · by_cases hxT : x = tvec K
    · subst hxT
      have hsum : ∑ j, ((((s j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 j (tvec (L := L) K) = ((theta a K s : ℝ) : ℂ) := by
        unfold theta; push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        unfold ind1 tvec
        by_cases hj : K ≤ j.val <;> simp [hj]
      rw [hsum]
      simp [hT]
      ring
    · simp [hx0, hxT]

theorem conjBy_ghz (a : Fin L → ℝ) (K : ℕ) (hK : K < L) (s : Fin L → ℤˣ) :
    conjBy (U1q a s) (Matrix.vecMulVec (ghz (L := L) K) (star (ghz K))) =
      Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) := by
  unfold conjBy
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, U1q_mulVec_ghz a K hK, ← Matrix.star_mulVec,
    U1q_mulVec_ghz a K hK]

theorem exp_unit (t : ℝ) : star (Complex.exp (-(Complex.I * (t : ℂ)))) * Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
  rw [conj_exp_neg_I, ← Complex.exp_add]; simp

theorem ghz_unit (K : ℕ) (hK : K < L) : star (ghz (L := L) K) ⬝ᵥ ghz K = 1 := by
  unfold ghz
  rw [two_point_unit _ _ (Ne.symm (tvec_ne K hK)), rr_sq]; simp; norm_num

theorem psiG_unit (a : Fin L → ℝ) (K : ℕ) (hK : K < L) (s : Fin L → ℤˣ) :
    star (psiG a K s) ⬝ᵥ psiG a K s = 1 := by
  unfold psiG
  rw [two_point_unit _ _ (Ne.symm (tvec_ne K hK)), rr_sq, exp_unit]; norm_num

theorem rhoG_density (K : ℕ) (hK : K < L) :
    IsDensity (Matrix.vecMulVec (ghz (L := L) K) (star (ghz K))) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace_vecMulVec, dotProduct_comm, ghz_unit K hK]

theorem fidG (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) (σ : Op (Fin L)) :
    (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * σ).trace =
      (1 / 2 : ℂ) * (σ 0 0 + star (Complex.exp (-(Complex.I * (theta a K s : ℂ)))) * σ (tvec K) 0 +
        Complex.exp (-(Complex.I * (theta a K s : ℂ))) * σ 0 (tvec K) + σ (tvec K) (tvec K)) := by
  unfold psiG
  rw [two_point, rr_sq, exp_unit, one_mul]

end GHZ

end L8

namespace L8
open L9

section Leaf
variable {L : ℕ}

theorem psd_minor {X : Type} [Fintype X] [DecidableEq X] (σ : Matrix X X ℂ) (hσ : σ.PosSemidef) (p q : X) :
    ‖σ q p‖ ^ 2 ≤ (σ p p).re * (σ q q).re := by
  have h := (hσ.submatrix ![p, q]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have hH := hσ.1
  have hpq : σ p q = star (σ q p) := by
    have := congrFun (congrFun hH.eq p) q
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hpp : (σ p p).im = 0 := by
    have := congrFun (congrFun hH.eq p) p
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hqq : (σ q q).im = 0 := by
    have := congrFun (congrFun hH.eq q) q
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  rw [hpq] at h
  have h3 := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.mul_re, hpp, hqq, mul_zero, sub_zero] at h3
  have h4 : (star (σ q p) * σ q p).re = ‖σ q p‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  have h5 : (star (σ q p) * σ q p).re = (star (σ q p)).re * (σ q p).re - (star (σ q p)).im * (σ q p).im := by
    rw [Complex.mul_re]
  rw [← h5, h4] at h3
  linarith

theorem diag_pair_le {X : Type} [Fintype X] [DecidableEq X] (σ : Matrix X X ℂ) (hσ : σ.PosSemidef)
    (hσ1 : σ.trace = 1) (p q : X) (hpq : p ≠ q) : (σ p p).re + (σ q q).re ≤ 1 := by
  have h1 := congrArg Complex.re hσ1
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] at h1
  have hnn : ∀ x, 0 ≤ (σ x x).re := fun x => (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := x))).1
  have h2 : ∑ x ∈ ({p, q} : Finset X), (σ x x).re ≤ ∑ x, (σ x x).re :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hnn x)
  rw [Finset.sum_pair hpq] at h2
  linarith

theorem leaf_ineqG (K : ℕ) (hK : K < L) (σ : Op (Fin L)) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ι : Type} [Fintype ι] (ws : ι → ℝ) (hws : ∀ i, 0 ≤ ws i) (θ : ι → ℝ) :
    ((∑ i, ws i) - ‖∑ i, ((ws i : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))‖) / 2 ≤
      ∑ i, ws i * (1 - ((1 / 2 : ℂ) * (σ 0 0 + star (Complex.exp (-(Complex.I * (θ i : ℂ)))) * σ (tvec K) 0 +
        Complex.exp (-(Complex.I * (θ i : ℂ))) * σ 0 (tvec K) + σ (tvec K) (tvec K))).re) := by
  set T := tvec (L := L) K with hTdef
  have hT : (0 : Fin L → Fin 2) ≠ T := Ne.symm (tvec_ne K hK)
  set A := (σ 0 0).re
  set B := (σ T T).re
  set γ := σ T 0
  have hH := hσ.1
  have h0T : σ 0 T = star γ := by
    have := congrFun (congrFun hH.eq 0) T
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have him0 : (σ 0 0).im = 0 := by
    have := congrFun (congrFun hH.eq 0) 0
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have himT : (σ T T).im = 0 := by
    have := congrFun (congrFun hH.eq T) T
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hA0 : 0 ≤ A := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := 0))).1
  have hB0 : 0 ≤ B := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := T))).1
  have hAB : A + B ≤ 1 := diag_pair_le σ hσ hσ1 0 T hT
  have hγ : ‖γ‖ ^ 2 ≤ A * B := psd_minor σ hσ 0 T
  set τ := (A + B) / 2 with hτ
  have hγτ : ‖γ‖ ≤ τ := by
    have h1 : ‖γ‖ ^ 2 ≤ τ ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have h2 : 0 ≤ τ := by linarith
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg γ]
  -- each term
  have hterm : ∀ i, ((1 / 2 : ℂ) * (σ 0 0 + star (Complex.exp (-(Complex.I * (θ i : ℂ)))) * γ +
      Complex.exp (-(Complex.I * (θ i : ℂ))) * σ 0 T + σ T T)).re =
      τ + (Complex.exp (Complex.I * (θ i : ℂ)) * γ).re := by
    intro i
    rw [h0T, conj_exp_neg_I]
    have e1 : Complex.exp (-(Complex.I * (θ i : ℂ))) * star γ = star (Complex.exp (Complex.I * (θ i : ℂ)) * γ) := by
      rw [star_mul', conj_exp_I, mul_comm]
    rw [e1]
    simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp only [hτ, A, B]
    have h12re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h12im : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h12re, h12im]
    ring
  simp_rw [hterm]
  -- Σ ws (1 - τ - Re(e γ)) = W (1-τ) - Re(γ Ψ)
  set Ψ := ∑ i, ((ws i : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) with hΨ
  have hsum : ∑ i, ws i * (1 - (τ + (Complex.exp (Complex.I * (θ i : ℂ)) * γ).re)) =
      (∑ i, ws i) * (1 - τ) - (γ * Ψ).re := by
    rw [hΨ, Finset.mul_sum, Complex.re_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show γ * (((ws i : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) =
      ((ws i : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ i : ℂ)) * γ) by ring, Complex.re_ofReal_mul]
    ring
  rw [hsum]
  have hre : (γ * Ψ).re ≤ τ * ‖Ψ‖ := by
    calc (γ * Ψ).re ≤ ‖γ * Ψ‖ := Complex.re_le_norm _
      _ = ‖γ‖ * ‖Ψ‖ := norm_mul _ _
      _ ≤ τ * ‖Ψ‖ := mul_le_mul_of_nonneg_right hγτ (norm_nonneg _)
  have hW : 0 ≤ ∑ i, ws i := Finset.sum_nonneg (fun i _ => hws i)
  have hτ2 : τ ≤ 1 / 2 := by linarith
  nlinarith [norm_nonneg Ψ]

end Leaf

end L8

namespace L8
open L9

section Prod
variable {L : ℕ}

/-- Cylinder weight under the biased product measure `P_ν / 2`. -/
noncomputable def wν (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (v : Fin L → Option ℤˣ) : ℝ :=
  (1 / 2) * ∏ j, ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR (v j) σ

noncomputable def zv (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) : ℂ :=
  ∏ j, (if K ≤ j.val ∧ v j = none then
    ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ) else 1)

noncomputable def phv (a : Fin L → ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) : ℂ :=
  ∏ j, (if K ≤ j.val then (v j).elim 1 (fun τ => Complex.exp (Complex.I * ((((τ : ℤ) : ℝ) * a j : ℝ) : ℂ)))
    else 1)

theorem sum_wR (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) :
    ∑ s, wR a ϵ K v s = wν a ϵ K 1 v + wν a ϵ K (-1) v := by
  unfold wR wν signDist
  have hp : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (biasedSignProb a ϵ K ν j (s j) * cylR (v j) (s j)) =
      ∏ j, ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR (v j) σ := fun ν =>
    (Fintype.prod_sum (fun j σ => biasedSignProb a ϵ K ν j σ * cylR (v j) σ)).symm
  rw [← hp 1, ← hp (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem exp_theta (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    Complex.exp (Complex.I * (theta a K s : ℂ)) =
      ∏ j, Complex.exp (Complex.I * (((if K ≤ j.val then (((s j : ℤ) : ℝ) * a j) else 0 : ℝ)) : ℂ)) := by
  unfold theta
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem factor_exp (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (ν : ℤˣ) (hν : ν = 1 ∨ ν = -1)
    (j : Fin L) :
    ∑ σ : ℤˣ, ((biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((if K ≤ j.val then (((σ : ℤ) : ℝ) * a j) else 0 : ℝ)) : ℂ)) =
      ((∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) *
        (if K ≤ j.val then (v j).elim 1 (fun τ => Complex.exp (Complex.I * ((((τ : ℤ) : ℝ) * a j : ℝ) : ℂ)))
          else 1) *
        (if K ≤ j.val ∧ v j = none then
          ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * (((((ν : ℤ) : ℝ) * signBias a ϵ K) * Real.sin (a j) : ℝ) : ℂ)
          else 1) := by
  by_cases hj : K ≤ j.val
  · have hjK : ¬ j.val < K := by omega
    have e1 : Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) = Complex.cos ((a j : ℝ) : ℂ) + Complex.sin ((a j : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have e2 : Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) = Complex.cos ((a j : ℝ) : ℂ) - Complex.sin ((a j : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((a j : ℝ) : ℂ)) = (-((a j : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]; ring
    rcases hv : v j with _ | τ
    · -- free tail coordinate
      simp only [hj, hv, if_true, and_self, Option.elim_none, mul_one]
      rw [sum_units, sum_units]
      unfold biasedSignProb cylR
      simp only [if_neg hjK, Option.elim_none, mul_one]
      rcases hν with h | h <;> subst h <;> push_cast <;> simp <;> rw [e1, e2] <;> ring
    · simp only [hj, hv, if_true, Option.elim_some, Option.some_ne_none, and_false, if_false, mul_one]
      have hc : ∀ σ, cylR (some τ) σ = if σ = τ then 1 else 0 := fun σ => rfl
      rw [Finset.sum_eq_single τ (fun σ _ hσ => by simp [hc, hσ]) (fun h => absurd (Finset.mem_univ τ) h),
        Finset.sum_eq_single τ (fun σ _ hσ => by simp [hc, hσ]) (fun h => absurd (Finset.mem_univ τ) h)]
  · simp only [hj, if_false, false_and, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast; rfl

end Prod

end L8

namespace L8
open L9

section Psi
variable {L : ℕ}

theorem psi_formula (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) :
    ∑ s, ((wR a ϵ K v s : ℝ) : ℂ) * Complex.exp (Complex.I * (theta a K s : ℂ)) =
      phv a K v * (((wν a ϵ K 1 v : ℝ) : ℂ) * zv a ϵ K v +
        ((wν a ϵ K (-1) v : ℝ) : ℂ) * (starRingEnd ℂ) (zv a ϵ K v)) := by
  set E : Fin L → ℤˣ → ℂ := fun j σ =>
    Complex.exp (Complex.I * (((if K ≤ j.val then (((σ : ℤ) : ℝ) * a j) else 0 : ℝ)) : ℂ)) with hE
  have hsummand : ∀ s : Fin L → ℤˣ, ((wR a ϵ K v s : ℝ) : ℂ) * Complex.exp (Complex.I * (theta a K s : ℂ)) =
      (1 / 2 : ℂ) * (∏ j, (((biasedSignProb a ϵ K 1 j (s j) * cylR (v j) (s j) : ℝ) : ℂ) * E j (s j)) +
        ∏ j, (((biasedSignProb a ϵ K (-1) j (s j) * cylR (v j) (s j) : ℝ) : ℂ) * E j (s j))) := by
    intro s
    rw [exp_theta]
    unfold wR signDist
    push_cast
    simp only [Finset.prod_mul_distrib, hE]
    ring
  simp_rw [hsummand]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hp : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (((biasedSignProb a ϵ K ν j (s j) * cylR (v j) (s j) : ℝ) : ℂ) * E j (s j)) =
      ∏ j, ∑ σ : ℤˣ, (((biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) * E j σ) := fun ν =>
    (Fintype.prod_sum (fun j σ => (((biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) * E j σ))).symm
  rw [hp 1, hp (-1)]
  simp only [hE]
  simp_rw [factor_exp a ϵ K v 1 (Or.inl rfl), factor_exp a ϵ K v (-1) (Or.inr rfl)]
  simp only [Finset.prod_mul_distrib]
  have hz1 : ∏ j : Fin L, (if K ≤ j.val ∧ v j = none then
      ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * (((((1 : ℤˣ) : ℤ) : ℝ) * signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ)
      else 1) = zv a ϵ K v := by
    unfold zv; refine Finset.prod_congr rfl (fun j _ => ?_); simp
  have hz2 : ∏ j : Fin L, (if K ≤ j.val ∧ v j = none then
      ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * (((((-1 : ℤˣ) : ℤ) : ℝ) * signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ)
      else 1) = (starRingEnd ℂ) (zv a ϵ K v) := by
    unfold zv; rw [map_prod]; refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs
    · simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one]
      push_cast; ring
    · simp
  rw [hz1, hz2]
  unfold wν phv
  push_cast
  ring

theorem norm_phv (a : Fin L → ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) : ‖phv a K v‖ = 1 := by
  unfold phv
  rw [norm_prod]
  refine Finset.prod_eq_one (fun j _ => ?_)
  split_ifs
  · rcases v j with _ | τ
    · simp
    · simp only [Option.elim_some]
      rw [Complex.norm_exp]; simp
  · simp

theorem norm_zv_le (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ)
    (hη : |signBias a ϵ K| ≤ 1) : ‖zv a ϵ K v‖ ≤ 1 := by
  unfold zv
  rw [norm_prod]
  refine Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => ?_)
  split_ifs
  · have h1 : ‖((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ)‖ ^ 2 =
        Real.cos (a j) ^ 2 + (signBias a ϵ K * Real.sin (a j)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
    have h2 : Real.cos (a j) ^ 2 + (signBias a ϵ K * Real.sin (a j)) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (a j)
      have h3 : (signBias a ϵ K) ^ 2 ≤ 1 := by
        have := sq_abs (signBias a ϵ K); nlinarith [abs_nonneg (signBias a ϵ K)]
      nlinarith [sq_nonneg (Real.sin (a j))]
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ))]
  · simp

theorem norm_mix (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(p : ℂ) * z + (q : ℂ) * (starRingEnd ℂ) z‖ ≤ (p + q) - 2 * p * q * z.im ^ 2 / (p + q) := by
  set w := (p : ℂ) * z + (q : ℂ) * (starRingEnd ℂ) z with hw
  have hwre : w.re = (p + q) * z.re := by rw [hw]; simp; ring
  have hwim : w.im = (p - q) * z.im := by rw [hw]; simp; ring
  have hn : ‖w‖ ^ 2 = ((p + q) * z.re) ^ 2 + ((p - q) * z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]; ring
  have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  set W := p + q
  set t := 2 * p * q * z.im ^ 2 / W with ht
  have hy2 : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
  have htW : t ≤ W / 2 := by
    rw [ht, div_le_iff₀ hpq]
    nlinarith [sq_nonneg (p - q), sq_nonneg z.im, mul_nonneg hp hq]
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hWt : t * W = 2 * p * q * z.im ^ 2 := by rw [ht]; field_simp
  have hsq : ‖w‖ ^ 2 ≤ (W - t) ^ 2 := by
    rw [hn]
    have e1 : (W - t) ^ 2 = W ^ 2 - 2 * (t * W) + t ^ 2 := by ring
    have e2 : (W * z.re) ^ 2 + ((p - q) * z.im) ^ 2 = W ^ 2 * (z.re ^ 2 + z.im ^ 2) - 4 * p * q * z.im ^ 2 := by
      simp only [W]; ring
    rw [e1, e2, hWt]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hz2)]
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg w]

end Psi

end L8

namespace L8
open L9

section Zbound
variable {L : ℕ}

theorem prod_diff {ι : Type} [DecidableEq ι] (S : Finset ι) (u w : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) : ‖∏ i ∈ S, u i - ∏ i ∈ S, w i‖ ≤ ∑ i ∈ S, ‖u i - w i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hU : ‖∏ i ∈ S, u i‖ ≤ 1 := by rw [norm_prod]; exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hu i)
    calc ‖u j * ∏ i ∈ S, u i - w j * ∏ i ∈ S, w i‖
        = ‖(u j - w j) * ∏ i ∈ S, u i + w j * (∏ i ∈ S, u i - ∏ i ∈ S, w i)‖ := by ring_nf
      _ ≤ ‖(u j - w j) * ∏ i ∈ S, u i‖ + ‖w j * (∏ i ∈ S, u i - ∏ i ∈ S, w i)‖ := norm_add_le _ _
      _ = ‖u j - w j‖ * ‖∏ i ∈ S, u i‖ + ‖w j‖ * ‖∏ i ∈ S, u i - ∏ i ∈ S, w i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖u j - w j‖ * 1 + 1 * ∑ i ∈ S, ‖u i - w i‖ := by
          gcongr
          · exact hw j
      _ = ‖u j - w j‖ + ∑ i ∈ S, ‖u i - w i‖ := by ring

theorem factor_close (x η : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ‖(((Real.cos x : ℝ) : ℂ) + Complex.I * ((η * Real.sin x : ℝ) : ℂ)) - Complex.exp (Complex.I * ((η * x : ℝ) : ℂ))‖ ≤ x ^ 2 := by
  have he : Complex.exp (Complex.I * ((η * x : ℝ) : ℂ)) = ((Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (η * x) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [he]
  have e : (((Real.cos x : ℝ) : ℂ) + Complex.I * ((η * Real.sin x : ℝ) : ℂ)) -
      (((Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (η * x) : ℝ) : ℂ)) =
      ((Real.cos x - Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((η * Real.sin x - Real.sin (η * x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  have hnorm : ‖((Real.cos x - Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((η * Real.sin x - Real.sin (η * x) : ℝ) : ℂ)‖ ≤
      |Real.cos x - Real.cos (η * x)| + |η * Real.sin x - Real.sin (η * x)| := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hηx0 : 0 ≤ η * x := mul_nonneg hη0 hx0
  have hηx : η * x ≤ x := by nlinarith
  -- cos part
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hc2 := Real.one_sub_sq_div_two_le_cos (x := η * x)
  have hc3 := Real.cos_le_one x
  have hc4 := Real.cos_le_one (η * x)
  have hcos : |Real.cos x - Real.cos (η * x)| ≤ x ^ 2 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (η * x), mul_le_mul hηx hηx hηx0 hx0]
  -- sin part
  have hsin : |η * Real.sin x - Real.sin (η * x)| ≤ x ^ 3 / 4 := by
    rcases eq_or_lt_of_le hx0 with h | h
    · subst h; simp
    have hs1 := Real.sin_le hx0
    have hs2 := Real.sin_gt_sub_cube h
    rcases eq_or_lt_of_le hηx0 with h' | h'
    · rw [← h']; simp
      have : η = 0 := by
        rcases eq_or_lt_of_le hη0 with h'' | h''
        · exact h''.symm
        · exfalso; have := mul_pos h'' h; linarith
      rw [this]; simp; positivity
    have hs3 := Real.sin_le hηx0
    have hs4 := Real.sin_gt_sub_cube h'
    have hcube : (η * x) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hηx0 hηx 3
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs1 hη0, mul_le_mul_of_nonneg_left hs2.le hη0,
      pow_nonneg hx0 3, mul_nonneg hη0 (pow_nonneg hx0 3)]
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  linarith

end Zbound

end L8

namespace L8
open L9

section Leaf8
variable {L : ℕ}

def freeT (K : ℕ) (v : Fin L → Option ℤˣ) : Finset (Fin L) :=
  Finset.univ.filter (fun j => K ≤ j.val ∧ v j = none)

theorem im_zv (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ)
    (hη0 : 0 ≤ signBias a ϵ K) (hη1 : signBias a ϵ K ≤ 1)
    (ha : ∀ j : Fin L, K ≤ j.val → 0 ≤ a j ∧ a j ≤ 1) :
    Real.sin (signBias a ϵ K * ∑ j ∈ freeT K v, a j) - ∑ j ∈ freeT K v, a j ^ 2 ≤ (zv a ϵ K v).im := by
  set η := signBias a ϵ K
  have hz : zv a ϵ K v = ∏ j ∈ freeT K v, (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)) := by
    unfold zv freeT; rw [Finset.prod_filter]
  have he : Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ)) =
      ∏ j ∈ freeT K v, Complex.exp (Complex.I * ((η * a j : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  have hfree : ∀ j ∈ freeT K v, K ≤ j.val := fun j hj => (Finset.mem_filter.mp hj).2.1
  have hdiff : ‖zv a ϵ K v - Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ))‖ ≤
      ∑ j ∈ freeT K v, a j ^ 2 := by
    rw [hz, he]
    set u : Fin L → ℂ := fun j => if K ≤ j.val then
      (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)) else 0 with hu
    set w : Fin L → ℂ := fun j => if K ≤ j.val then Complex.exp (Complex.I * ((η * a j : ℝ) : ℂ)) else 0 with hw
    have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
      intro j; simp only [hu]; split_ifs with h
      · have h1 : ‖((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)‖ ^ 2 =
            Real.cos (a j) ^ 2 + (η * Real.sin (a j)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
        have h2 := Real.sin_sq_add_cos_sq (a j)
        have h3 : (η * Real.sin (a j)) ^ 2 ≤ Real.sin (a j) ^ 2 := by
          have hη2 : η ^ 2 ≤ 1 := by nlinarith
          rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hη2 (sq_nonneg (Real.sin (a j)))]
        by_contra hc; push Not at hc
        nlinarith [norm_nonneg (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ))]
      · simp
    have hw1 : ∀ j, ‖w j‖ ≤ 1 := by
      intro j; simp only [hw]; split_ifs
      · rw [Complex.norm_exp]; simp
      · simp
    have e1 : ∏ j ∈ freeT K v, (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)) =
        ∏ j ∈ freeT K v, u j := Finset.prod_congr rfl (fun j hj => by simp [hu, hfree j hj])
    have e2 : ∏ j ∈ freeT K v, Complex.exp (Complex.I * ((η * a j : ℝ) : ℂ)) = ∏ j ∈ freeT K v, w j :=
      Finset.prod_congr rfl (fun j hj => by simp [hw, hfree j hj])
    rw [e1, e2]
    refine le_trans (prod_diff _ u w hu1 hw1) (Finset.sum_le_sum (fun j hj => ?_))
    simp only [hu, hw, if_pos (hfree j hj)]
    exact factor_close (a j) η (ha j (hfree j hj)).1 (ha j (hfree j hj)).2 hη0 hη1
  have him : (Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ))).im =
      Real.sin (η * ∑ j ∈ freeT K v, a j) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have h3 := Complex.abs_im_le_norm (zv a ϵ K v - Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ)))
  rw [Complex.sub_im, him] at h3
  have h4 := neg_abs_le ((zv a ϵ K v).im - Real.sin (η * ∑ j ∈ freeT K v, a j))
  linarith

theorem wν_nonneg (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (v : Fin L → Option ℤˣ) :
    0 ≤ wν a ϵ K ν v := by
  unfold wν
  refine mul_nonneg (by norm_num) (Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun σ _ =>
    mul_nonneg (biased_nonneg a hpos ϵ K ν j σ) (cylR_nonneg _ _))))

end Leaf8

end L8

namespace L8
open L9

section Tree8
variable {L : ℕ}

theorem leaf8 (K : ℕ) (hK : K < L) (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (ϵ : ℝ) (v : Fin L → Option ℤˣ)
    (hη : |signBias a ϵ K| ≤ 1) (σ : Op (Fin L)) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v) * (zv a ϵ K v).im ^ 2 ≤
      ∑ s, wR a ϵ K v s * (1 - (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * σ).trace.re) := by
  simp_rw [fidG]
  have h := leaf_ineqG K hK σ hσ hσ1 (wR a ϵ K v) (wR_nonneg a hpos ϵ K v) (theta a K)
  rw [psi_formula, norm_mul, norm_phv, one_mul, sum_wR] at h
  set p := wν a ϵ K 1 v with hp
  set q := wν a ϵ K (-1) v with hq
  have hp0 : 0 ≤ p := wν_nonneg a hpos ϵ K 1 v
  have hq0 : 0 ≤ q := wν_nonneg a hpos ϵ K (-1) v
  rcases eq_or_lt_of_le (add_nonneg hp0 hq0) with hW | hW
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    rw [hp', hq'] at h ⊢
    simp at h ⊢
    linarith
  · have hm := norm_mix p q hp0 hq0 hW (zv a ϵ K v) (norm_zv_le a ϵ K v hη)
    have e : p * q / (p + q) * (zv a ϵ K v).im ^ 2 = (2 * p * q * (zv a ϵ K v).im ^ 2 / (p + q)) / 2 := by
      field_simp
    rw [e]
    linarith

theorem wν_update (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ)
    (hv : v i = none) :
    wν a ϵ K ν (Function.update v i (some σ)) = biasedSignProb a ϵ K ν i σ * wν a ϵ K ν v := by
  unfold wν
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν j σ' * cylR (v j) σ')
      (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν j σ' *
      cylR (Function.update v i (some σ) j) σ' =
      ∏ j ∈ Finset.univ.erase i, ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν j σ' * cylR (v j) σ' := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, hv]
  have h1 : ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν i σ' * cylR (some σ) σ' = biasedSignProb a ϵ K ν i σ := by
    have hc : ∀ σ', cylR (some σ) σ' = if σ' = σ then 1 else 0 := fun σ' => rfl
    simp only [hc, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ σ)]
  have h2 : ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν i σ' * cylR none σ' = 1 := by
    have hc : ∀ σ', cylR none σ' = 1 := fun σ' => rfl
    simp only [hc, mul_one]
    exact sum_biased a ϵ K ν i
  rw [h1, h2]
  ring

noncomputable def hf (p q : ℝ) : ℝ := p * q / (p + q)

theorem hf_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ hf p q := by
  unfold hf; positivity

theorem hf_half (p q : ℝ) : hf (p / 2) (q / 2) + hf (p / 2) (q / 2) = hf p q := by
  unfold hf
  rcases eq_or_ne (p + q) 0 with h | h
  · have : p / 2 + q / 2 = 0 := by linarith
    rw [this, h]; simp
  · have h2 : p / 2 + q / 2 ≠ 0 := by intro h'; apply h; linarith
    field_simp; ring

theorem hf_split (p q η : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 - η ^ 2) * hf p q ≤ hf (p * ((1 + η) / 2)) (q * ((1 - η) / 2)) + hf (p * ((1 - η) / 2)) (q * ((1 + η) / 2)) := by
  have hA0 : 0 ≤ hf (p * ((1 + η) / 2)) (q * ((1 - η) / 2)) :=
    hf_nonneg _ _ (by nlinarith) (by nlinarith)
  have hB0 : 0 ≤ hf (p * ((1 - η) / 2)) (q * ((1 + η) / 2)) :=
    hf_nonneg _ _ (by nlinarith) (by nlinarith)
  rcases eq_or_lt_of_le hp with hp' | hp'
  · subst hp'
    have h0 : hf 0 q = 0 := by unfold hf; simp
    rw [h0, mul_zero]; linarith
  rcases eq_or_lt_of_le hq with hq' | hq'
  · subst hq'
    have h0 : hf p 0 = 0 := by unfold hf; simp
    rw [h0, mul_zero]; linarith
  rcases eq_or_lt_of_le hη1 with he | he
  · subst he
    have : (1 : ℝ) - 1 ^ 2 = 0 := by norm_num
    rw [this, zero_mul]; linarith
  set A := p * ((1 + η) / 2) + q * ((1 - η) / 2) with hAdef
  set B := p * ((1 - η) / 2) + q * ((1 + η) / 2) with hBdef
  have hA : 0 < A := by rw [hAdef]; nlinarith
  have hB : 0 < B := by rw [hBdef]; nlinarith
  have hpq : 0 < p + q := by linarith
  have hAB : A + B = p + q := by rw [hAdef, hBdef]; ring
  have h4 : 4 * (A * B) ≤ (p + q) ^ 2 := by rw [← hAB]; nlinarith [sq_nonneg (A - B)]
  have hc : 0 ≤ p * q * (1 - η ^ 2) := by
    have : 0 ≤ 1 - η ^ 2 := by nlinarith
    positivity
  unfold hf
  rw [← hAdef, ← hBdef, div_add_div _ _ hA.ne' hB.ne', mul_div_assoc', div_le_div_iff₀ hpq (mul_pos hA hB)]
  have hnum : (p * ((1 + η) / 2) * (q * ((1 - η) / 2)) * B + A * (p * ((1 - η) / 2) * (q * ((1 + η) / 2)))) =
      p * q * (1 - η ^ 2) / 4 * (A + B) := by ring
  rw [hnum, hAB]
  nlinarith [mul_le_mul_of_nonneg_left h4 hc]

end Tree8

end L8

namespace L8
open L9

section TreeInd8
variable {L : ℕ}

def numFixed (v : Fin L → Option ℤˣ) : ℕ := (Finset.univ.filter (fun j => v j ≠ none)).card

theorem numFixed_update (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ) (hv : v i = none) :
    numFixed (Function.update v i (some σ)) = numFixed v + 1 := by
  unfold numFixed
  have : Finset.univ.filter (fun j => Function.update v i (some σ) j ≠ none) =
      insert i (Finset.univ.filter (fun j => v j ≠ none)) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hji]
  rw [this, Finset.card_insert_of_notMem (by simp [hv])]

noncomputable def rhoG (K : ℕ) : Op (Fin L) := Matrix.vecMulVec (ghz (L := L) K) (star (ghz K))

noncomputable def errT (a : Fin L → ℝ) (K : ℕ) (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L))) (s : Fin L → ℤˣ) : ℝ :=
  1 - (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * (T.run (signOracle s)).apply (rhoG K)).trace.re

theorem tree8 (K : ℕ) (hK : K < L) (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (ϵ : ℝ)
    (hη0 : 0 ≤ signBias a ϵ K) (hη1 : signBias a ϵ K ≤ 1) (Q : ℕ) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hY : ∀ v : Fin L → Option ℤˣ, numFixed v ≤ Q → Y ≤ (zv a ϵ K v).im ^ 2)
    (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L))) :
    ∀ D, T.DepthLE D → ∀ v : Fin L → Option ℤˣ, numFixed v + D ≤ Q →
      (1 - signBias a ϵ K ^ 2) ^ D * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) ≤
        ∑ s, wR a ϵ K v s * errT a K T s := by
  set η := signBias a ϵ K with hηdef
  have hq0 : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hq1 : 1 - η ^ 2 ≤ 1 := by nlinarith
  induction T with
  | leaf Φ =>
    intro D _ v hv
    have hX := apply_density Φ (rhoG K) (rhoG_density K hK)
    have h := leaf8 K hK a hpos ϵ v (by rw [abs_le]; constructor <;> linarith) _ hX.1 hX.2
    have hYv := hY v (by omega)
    have hhf := hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v)
    have hpow : (1 - η ^ 2) ^ D ≤ 1 := pow_le_one₀ hq0 hq1
    have e : ∀ s, errT a K (QTree.leaf Φ) s =
        1 - (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * Φ.apply (rhoG K)).trace.re := fun s => rfl
    simp_rw [e]
    unfold hf at hhf ⊢
    calc (1 - η ^ 2) ^ D * Y * (wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v))
        ≤ 1 * Y * (wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v)) := by
          gcongr
      _ ≤ wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v) * (zv a ϵ K v).im ^ 2 := by
          rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hYv hhf
      _ ≤ _ := h
  | query i next ih =>
    intro D hD v hv
    cases D with
    | zero => exact hD.elim
    | succ D' =>
      have hD' : ∀ x, (next x).DepthLE D' := hD
      have e1 : ∀ s, wR a ϵ K v s * errT a K (QTree.query i next) s =
          ∑ σ : ℤˣ, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * errT a K (next σ) s := by
        intro s
        have : errT a K (QTree.query i next) s = errT a K (next (s i)) s := rfl
        rw [this]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      simp_rw [e1]
      rw [Finset.sum_comm]
      have hpowle : (1 - η ^ 2) ^ (D' + 1) ≤ (1 - η ^ 2) ^ D' := pow_le_pow_of_le_one hq0 hq1 (by omega)
      rcases hvi : v i with _ | τ
      · -- fresh coordinate
        have hsplit : ∀ σ : ℤˣ, ∑ s, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * errT a K (next σ) s =
            ∑ s, wR a ϵ K (Function.update v i (some σ)) s * errT a K (next σ) s := by
          intro σ
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [wR_split a ϵ K v i σ (Or.inl hvi)]
        simp_rw [hsplit]
        have hIH : ∀ σ : ℤˣ, (1 - η ^ 2) ^ D' * Y *
            hf (wν a ϵ K 1 (Function.update v i (some σ))) (wν a ϵ K (-1) (Function.update v i (some σ))) ≤
            ∑ s, wR a ϵ K (Function.update v i (some σ)) s * errT a K (next σ) s := by
          intro σ
          refine ih σ D' (hD' σ) _ ?_
          rw [numFixed_update v i σ hvi]; omega
        rw [sum_units]
        have hfs : (1 - η ^ 2) * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) ≤
            hf (wν a ϵ K 1 (Function.update v i (some 1))) (wν a ϵ K (-1) (Function.update v i (some 1))) +
            hf (wν a ϵ K 1 (Function.update v i (some (-1)))) (wν a ϵ K (-1) (Function.update v i (some (-1)))) := by
          simp only [wν_update a ϵ K _ v i _ hvi]
          unfold biasedSignProb
          by_cases hiK : i.val < K
          · simp only [if_pos hiK]
            have := hf_half (wν a ϵ K 1 v) (wν a ϵ K (-1) v)
            have hhf := hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v)
            rw [show (1 : ℝ) / 2 * wν a ϵ K 1 v = wν a ϵ K 1 v / 2 by ring,
              show (1 : ℝ) / 2 * wν a ϵ K (-1) v = wν a ϵ K (-1) v / 2 by ring, this]
            nlinarith
          · simp only [if_neg hiK]
            have h := hf_split (wν a ϵ K 1 v) (wν a ϵ K (-1) v) η (wν_nonneg a hpos ϵ K 1 v)
              (wν_nonneg a hpos ϵ K (-1) v) hη0 hη1
            have e1 : (((1 * 1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
            have e2 : (((-1 * 1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
            have e3 : (((1 * -1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
            have e4 : (((-1 * -1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
            rw [e1, e2, e3, e4]
            simp only [← hηdef]
            convert h using 2 <;> ring_nf
        have hY' : 0 ≤ (1 - η ^ 2) ^ D' * Y := mul_nonneg (pow_nonneg hq0 _) hY0
        have hhf := hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v)
        calc (1 - η ^ 2) ^ (D' + 1) * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)
            = (1 - η ^ 2) ^ D' * Y * ((1 - η ^ 2) * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)) := by ring
          _ ≤ (1 - η ^ 2) ^ D' * Y * (hf (wν a ϵ K 1 (Function.update v i (some 1))) (wν a ϵ K (-1) (Function.update v i (some 1))) +
            hf (wν a ϵ K 1 (Function.update v i (some (-1)))) (wν a ϵ K (-1) (Function.update v i (some (-1))))) :=
              mul_le_mul_of_nonneg_left hfs hY'
          _ ≤ _ := by rw [mul_add]; exact add_le_add (hIH 1) (hIH (-1))
      · -- already fixed coordinate
        have hzero : ∀ σ : ℤˣ, σ ≠ τ →
            ∑ s, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * errT a K (next σ) s = 0 := by
          intro σ hσ
          refine Finset.sum_eq_zero (fun s _ => ?_)
          rw [wR_zero a ϵ K v i σ τ hvi (Ne.symm hσ), zero_mul]
        rw [Finset.sum_eq_single τ (fun σ _ hσ => hzero σ hσ) (fun h => absurd (Finset.mem_univ τ) h)]
        have hsame : ∀ s, wR a ϵ K v s * (if s i = τ then 1 else 0) = wR a ϵ K v s := by
          intro s
          rw [wR_split a ϵ K v i τ (Or.inr hvi)]
          congr 1
          rw [← hvi, Function.update_eq_self]
        simp_rw [hsame]
        have hih := ih τ D' (hD' τ) v (by omega)
        have hY' : 0 ≤ Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) :=
          mul_nonneg hY0 (hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v))
        calc (1 - η ^ 2) ^ (D' + 1) * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)
            = (1 - η ^ 2) ^ (D' + 1) * (Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)) := by ring
          _ ≤ (1 - η ^ 2) ^ D' * (Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)) :=
              mul_le_mul_of_nonneg_right hpowle hY'
          _ = (1 - η ^ 2) ^ D' * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) := by ring
          _ ≤ _ := hih

end TreeInd8

end L8

namespace L8
open L9

section Tail
variable {L : ℕ}

theorem tail_split (a : Fin L → ℝ) (K : ℕ) (hK : K < L) :
    tailMass a K = a ⟨K, hK⟩ + tailMass a (K + 1) := by
  unfold tailMass
  have : Finset.univ.filter (fun i : Fin L => K ≤ i.val) =
      insert ⟨K, hK⟩ (Finset.univ.filter (fun i : Fin L => K + 1 ≤ i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · left; ext; simp [h']
      · right; omega
    · rintro (h | h)
      · rw [h]
      · omega
  rw [this, Finset.sum_insert (by simp)]

theorem tail_le (a : Fin L → ℝ) (ha : Antitone a) (K : ℕ) (hK : K < L) (j : Fin L) (hj : K ≤ j.val) :
    a j ≤ a ⟨K, hK⟩ := ha (show (⟨K, hK⟩ : Fin L) ≤ j from by rw [Fin.le_iff_val_le_val]; exact hj)

theorem first_tail_bound (a : Fin L → ℝ) (ha : IsHardCoeff a) (ϵ : ℝ) (hϵ : 0 < ϵ) (K : ℕ) (hK : K < L)
    (hS : IsSplitArgmin a ϵ K) : a ⟨K, hK⟩ * tailMass a K ≤ ϵ := by
  have h := hS.2 (K + 1) (by omega)
  have hsplit := tail_split a K hK
  have h0 : 0 ≤ tailMass a (K + 1) := Finset.sum_nonneg (fun i _ => (ha.2.1 i).le)
  have ha0 : 0 < a ⟨K, hK⟩ := ha.2.1 _
  push_cast at h
  have h2 : tailMass a K ^ 2 / ϵ ≤ 1 + tailMass a (K + 1) ^ 2 / ϵ := by linarith
  rw [div_le_iff₀ hϵ, add_mul, one_mul, div_mul_cancel₀ _ hϵ.ne'] at h2
  rw [hsplit] at h2 ⊢
  nlinarith

theorem free_sum_lower (a : Fin L → ℝ) (ha : IsHardCoeff a) (K : ℕ) (hK : K < L) (v : Fin L → Option ℤˣ) :
    tailMass a K - numFixed v * a ⟨K, hK⟩ ≤ ∑ j ∈ freeT K v, a j := by
  unfold tailMass freeT numFixed
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : Fin L => K ≤ i.val))
    (fun j => v j = none) a
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hfix : ∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none), a j ≤
      (Finset.univ.filter (fun j : Fin L => v j ≠ none)).card * a ⟨K, hK⟩ := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none), a j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none), a ⟨K, hK⟩ :=
          Finset.sum_le_sum (fun j hj => tail_le a ha.1 K hK j (Finset.mem_filter.mp hj).2.1)
      _ = (Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none)).card * a ⟨K, hK⟩ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Finset.univ.filter (fun j : Fin L => v j ≠ none)).card * a ⟨K, hK⟩ := by
          apply mul_le_mul_of_nonneg_right _ (ha.2.1 _).le
          exact_mod_cast Finset.card_le_card (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2)
  linarith

theorem free_sq_le (a : Fin L → ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) :
    ∑ j ∈ freeT K v, a j ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L => K ≤ i.val), a i ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
    simp only [freeT, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1)
    (fun j _ _ => sq_nonneg _)

theorem Ybound (ϵ lam η Λ S : ℝ) (hϵ : 0 < ϵ) (hϵ0 : ϵ ≤ 1 / 200) (hlam : 0 < lam) (hη : η = 16 * Real.sqrt ϵ / lam)
    (hΛ1 : 9 / 10 * lam ≤ Λ) (hΛ2 : Λ ≤ lam) (hS : S ≤ ϵ) (y : ℝ) (hy : Real.sin (η * Λ) - S ≤ y) :
    81 * ϵ ≤ y ^ 2 := by
  have hs : 0 < Real.sqrt ϵ := Real.sqrt_pos.mpr hϵ
  have hss : Real.sqrt ϵ ^ 2 = ϵ := Real.sq_sqrt hϵ.le
  have hsle : Real.sqrt ϵ ≤ 1 / 14 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hηe : η * Λ = 16 * Real.sqrt ϵ * Λ / lam := by rw [hη]; ring
  have hηΛ1 : 72 / 5 * Real.sqrt ϵ ≤ η * Λ := by
    rw [hηe, le_div_iff₀ hlam]; nlinarith
  have hηΛ2 : η * Λ ≤ 16 * Real.sqrt ϵ := by
    rw [hηe, div_le_iff₀ hlam]; nlinarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hle : η * Λ ≤ Real.pi / 2 := by nlinarith
  have h0 : 0 ≤ η * Λ := by nlinarith
  have hsin := Real.mul_le_sin h0 hle
  have h1 : 2 / Real.pi * (η * Λ) ≥ 9 * Real.sqrt ϵ + ϵ := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    have : ϵ ≤ Real.sqrt ϵ / 14 := by nlinarith
    nlinarith
  have hy9 : 9 * Real.sqrt ϵ ≤ y := by linarith
  have : (9 * Real.sqrt ϵ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy9 2
  nlinarith

end Tail

end L8

namespace L7
open L9

section Embed
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def eS (S : Finset Y) : (Y → Fin 2) ≃ ((S → Fin 2) × ({q // q ∉ S} → Fin 2)) :=
  Equiv.piEquivPiSubtypeProd (fun q => q ∈ S) (fun _ => Fin 2)

theorem embedOp_eq (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOp S u = Matrix.reindex (eS S).symm (eS S).symm
      (Matrix.kroneckerMap (· * ·) u (1 : Matrix ({q // q ∉ S} → Fin 2) ({q // q ∉ S} → Fin 2) ℂ)) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply]
  unfold embedOp
  simp only [Matrix.of_apply]
  by_cases h : ∀ q, q ∉ S → x q = y q
  · rw [if_pos h]
    have : (eS S x).2 = (eS S y).2 := by funext q; exact h q.1 q.2
    rw [this, Matrix.one_apply_eq, mul_one]; rfl
  · rw [if_neg h]
    have : (eS S x).2 ≠ (eS S y).2 := by
      intro h'; apply h; intro q hq; exact congrFun h' ⟨q, hq⟩
    rw [Matrix.one_apply_ne this, mul_zero]

theorem embedOp_unitary (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (S → Fin 2) ℂ) : embedOp S u ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', embedOp_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [← Matrix.star_eq_conjTranspose, hu, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem circuit_unitary (c : Circuit Y) : c.unitary ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ := by
  unfold Circuit.unitary
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.support g.u g.unitary

end Embed

end L7

namespace L7
open L9

section Embed1
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def embed1 (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) : Op Y :=
  Matrix.of fun x y => if (∀ r, r ≠ q → x r = y r) then M (x q) (y q) else 0

theorem sum_collapse (q : Y) (x : Y → Fin 2) (g : (Y → Fin 2) → ℂ)
    (hg : ∀ z, ¬ (∀ r, r ≠ q → x r = z r) → g z = 0) :
    ∑ z, g z = ∑ b : Fin 2, g (Function.update x q b) := by
  rw [Fin.sum_univ_two]
  apply Fintype.sum_eq_add
  · intro h
    have := congrFun h q
    simp at this
  · intro z ⟨h0, h1⟩
    apply hg
    intro hz
    have hz' : z = Function.update x q (z q) := by
      funext r
      by_cases hr : r = q
      · subst hr; simp
      · rw [Function.update_of_ne hr]; exact (hz r hr).symm
    rcases Fin.exists_fin_two.mp ⟨z q, rfl⟩ with h | h
    · exact h0 (by rw [hz', h])
    · exact h1 (by rw [hz', h])

theorem embed1_mul_apply (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Op Y) (x y : Y → Fin 2) :
    (embed1 q M * N) x y = ∑ b : Fin 2, M (x q) b * N (Function.update x q b) y := by
  rw [Matrix.mul_apply]
  rw [sum_collapse q x (fun z => embed1 q M x z * N z y)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold embed1
    rw [Matrix.of_apply, if_pos (fun r hr => by rw [Function.update_of_ne hr]), Function.update_self]
  · intro z hz
    unfold embed1
    rw [Matrix.of_apply, if_neg hz, zero_mul]

theorem mul_embed1_apply (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Op Y) (x y : Y → Fin 2) :
    (N * embed1 q M) x y = ∑ b : Fin 2, N x (Function.update y q b) * M b (y q) := by
  rw [Matrix.mul_apply]
  rw [sum_collapse q y (fun z => N x z * embed1 q M z y)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold embed1
    rw [Matrix.of_apply, if_pos (fun r hr => by rw [Function.update_of_ne hr]), Function.update_self]
  · intro z hz
    unfold embed1
    rw [Matrix.of_apply, if_neg (fun h => hz (fun r hr => (h r hr).symm)), mul_zero]

theorem embed1_mulVec (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) (f : (Y → Fin 2) → ℂ) (x : Y → Fin 2) :
    (embed1 q M *ᵥ f) x = ∑ b : Fin 2, M (x q) b * f (Function.update x q b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_collapse q x (fun z => embed1 q M x z * f z)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold embed1
    rw [Matrix.of_apply, if_pos (fun r hr => by rw [Function.update_of_ne hr]), Function.update_self]
  · intro z hz
    unfold embed1
    rw [Matrix.of_apply, if_neg hz, zero_mul]

theorem embed1_mul (q : Y) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 q M * embed1 q N = embed1 q (M * N) := by
  ext x y
  rw [embed1_mul_apply]
  unfold embed1
  simp only [Matrix.of_apply]
  by_cases h : ∀ r, r ≠ q → x r = y r
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [if_pos (fun r hr => by rw [Function.update_of_ne hr]; exact h r hr), Function.update_self]
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [if_neg (fun h' => h (fun r hr => by have := h' r hr; rwa [Function.update_of_ne hr] at this)), mul_zero]

theorem embed1_one (q : Y) : embed1 q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  unfold embed1
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases h' : ∀ r, r ≠ q → x r = y r
    · rw [if_pos h']
      have : x q ≠ y q := by
        intro hq; apply h; funext r; by_cases hr : r = q
        · subst hr; exact hq
        · exact h' r hr
      rw [if_neg this]
    · rw [if_neg h']

theorem embed1_conjTranspose (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) : (embed1 q M)ᴴ = embed1 q Mᴴ := by
  ext x y
  unfold embed1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ r, r ≠ q → x r = y r
  · rw [if_pos h, if_pos (fun r hr => (h r hr).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun r hr => (h' r hr).symm)), star_zero]

end Embed1

end L7

namespace L7
open L9

section Inv
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem embedOp_comm (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) (q : Y) (hq : q ∉ S)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : embedOp S u * embed1 q M = embed1 q M * embedOp S u := by
  ext x y
  rw [mul_embed1_apply, embed1_mul_apply]
  set C := ∀ r, r ∉ S → r ≠ q → x r = y r with hCdef
  have hsub1 : ∀ b : Fin 2, (fun r : S => Function.update y q b r) = (fun r : S => y r) := by
    intro b; funext r; rw [Function.update_of_ne (fun h => hq (by rw [← h]; exact r.2))]
  have hsub2 : ∀ b : Fin 2, (fun r : S => Function.update x q b r) = (fun r : S => x r) := by
    intro b; funext r; rw [Function.update_of_ne (fun h => hq (by rw [← h]; exact r.2))]
  have hc1 : ∀ b : Fin 2, (∀ r, r ∉ S → x r = Function.update y q b r) ↔ (x q = b ∧ C) := by
    intro b; constructor
    · intro h; refine ⟨by have := h q hq; simpa using this, fun r hr hrq => ?_⟩
      have := h r hr; rwa [Function.update_of_ne hrq] at this
    · rintro ⟨h1, h2⟩ r hr
      by_cases hrq : r = q
      · subst hrq; simp [h1]
      · rw [Function.update_of_ne hrq]; exact h2 r hr hrq
  have hc2 : ∀ b : Fin 2, (∀ r, r ∉ S → Function.update x q b r = y r) ↔ (b = y q ∧ C) := by
    intro b; constructor
    · intro h; refine ⟨by have := h q hq; simpa using this, fun r hr hrq => ?_⟩
      have := h r hr; rwa [Function.update_of_ne hrq] at this
    · rintro ⟨h1, h2⟩ r hr
      by_cases hrq : r = q
      · subst hrq; simp [h1]
      · rw [Function.update_of_ne hrq]; exact h2 r hr hrq
  unfold embedOp
  simp only [Matrix.of_apply]
  have e1 : ∀ b : Fin 2, (if ∀ r, r ∉ S → x r = Function.update y q b r then
      u (fun r : S => x r) (fun r : S => Function.update y q b r) else 0) * M b (y q) =
      if b = x q then (if C then u (fun r : S => x r) (fun r : S => y r) * M (x q) (y q) else 0) else 0 := by
    intro b
    by_cases hb : b = x q
    · subst hb
      by_cases hC : C
      · rw [if_pos ((hc1 _).mpr ⟨rfl, hC⟩), if_pos rfl, if_pos hC, hsub1]
      · rw [if_neg (fun h => hC ((hc1 _).mp h).2), if_pos rfl, if_neg hC, zero_mul]
    · rw [if_neg (fun h => hb ((hc1 b).mp h).1.symm), if_neg hb, zero_mul]
  have e2 : ∀ b : Fin 2, M (x q) b * (if ∀ r, r ∉ S → Function.update x q b r = y r then
      u (fun r : S => Function.update x q b r) (fun r : S => y r) else 0) =
      if b = y q then (if C then u (fun r : S => x r) (fun r : S => y r) * M (x q) (y q) else 0) else 0 := by
    intro b
    by_cases hb : b = y q
    · subst hb
      by_cases hC : C
      · rw [if_pos ((hc2 _).mpr ⟨rfl, hC⟩), if_pos rfl, if_pos hC, hsub2, mul_comm]
      · rw [if_neg (fun h => hC ((hc2 _).mp h).2), if_pos rfl, if_neg hC, mul_zero]
    · rw [if_neg (fun h => hb ((hc2 b).mp h).1), if_neg hb, mul_zero]
  simp_rw [e1, e2]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

/-- A single-qubit gate as an `embed1`. -/
def u1 (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun b b' => u (fun _ => b) (fun _ => b')

theorem embedOp_single (q : Y) (S : Finset Y) (hS : S = {q}) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOp S u = embed1 q (u1 S u) := by
  subst hS
  ext x y
  unfold embedOp embed1 u1
  simp only [Matrix.of_apply, Finset.mem_singleton]
  have hx : (fun r : ({q} : Finset Y) => x r) = (fun _ => x q) := by
    funext r; rw [Finset.mem_singleton.mp r.2]
  have hy : (fun r : ({q} : Finset Y) => y r) = (fun _ => y q) := by
    funext r; rw [Finset.mem_singleton.mp r.2]
  rw [hx, hy]

def eq1 (q : Y) : Fin 2 ≃ (({q} : Finset Y) → Fin 2) where
  toFun b := fun _ => b
  invFun f := f ⟨q, Finset.mem_singleton_self q⟩
  left_inv b := rfl
  right_inv f := by
    funext r
    have : r = ⟨q, Finset.mem_singleton_self q⟩ := Subtype.ext (Finset.mem_singleton.mp r.2)
    rw [this]

theorem u1_unitary (q : Y) (S : Finset Y) (hS : S = {q}) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (S → Fin 2) ℂ) : u1 S u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  subst hS
  have : u1 ({q} : Finset Y) u = u.submatrix (eq1 q) (eq1 q) := rfl
  rw [this, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose]
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [hu]
  exact Matrix.submatrix_one_equiv _

/-- The invariant: every qubit of `U` carries a pure state uncorrelated with the rest. -/
def Inv (U : Finset Y) (v : (Y → Fin 2) → ℂ) : Prop :=
  ∀ q ∈ U, ∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧ embed1 q (Matrix.vecMulVec φ (star φ)) *ᵥ v = v

theorem inv_gate (U : Finset Y) (g : Gate Y) (hg : ∀ q ∈ U, q ∉ g.support ∨ g.support = {q})
    (v : (Y → Fin 2) → ℂ) (hv : Inv U v) : Inv U (g.op *ᵥ v) := by
  intro q hq
  obtain ⟨φ, hφ1, hφ⟩ := hv q hq
  rcases hg q hq with h | h
  · refine ⟨φ, hφ1, ?_⟩
    unfold Gate.op
    rw [Matrix.mulVec_mulVec, ← embedOp_comm _ _ q h, ← Matrix.mulVec_mulVec, hφ]
  · set w := u1 g.support g.u with hw
    have hwu := u1_unitary q g.support h g.u g.unitary
    have hop : g.op = embed1 q w := embedOp_single q g.support h g.u
    refine ⟨w *ᵥ φ, ?_, ?_⟩
    · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.mem_unitaryGroup_iff'] at hwu
      rw [← Matrix.star_eq_conjTranspose, hwu, Matrix.one_mulVec, hφ1]
    · rw [hop]
      have hP : Matrix.vecMulVec (w *ᵥ φ) (star (w *ᵥ φ)) = w * Matrix.vecMulVec φ (star φ) * wᴴ := by
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
      rw [hP, ← embed1_mul, ← embed1_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        embed1_mul q wᴴ w]
      rw [Matrix.mem_unitaryGroup_iff'] at hwu
      rw [← Matrix.star_eq_conjTranspose, hwu, embed1_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, hφ]

theorem unitary_cons (g : Gate Y) (W : Circuit Y) : Circuit.unitary (g :: W) = Circuit.unitary W * g.op := by
  unfold Circuit.unitary
  simp [List.reverse_cons, List.prod_append]

theorem inv_circuit (U : Finset Y) (W : Circuit Y)
    (hW : ∀ g ∈ W, ∀ q ∈ U, q ∉ g.support ∨ g.support = {q}) :
    ∀ v, Inv U v → Inv U (W.unitary *ᵥ v) := by
  induction W with
  | nil => intro v hv; simpa [Circuit.unitary] using hv
  | cons g W ih =>
    intro v hv
    rw [unitary_cons, ← Matrix.mulVec_mulVec]
    exact ih (fun g' hg' => hW g' (List.mem_cons_of_mem g hg')) _
      (inv_gate U g (hW g List.mem_cons_self) v hv)

end Inv

end L7

namespace L7
open L9

section Out
variable {X : Type} [Fintype X] [DecidableEq X]

def extZ (m : ℕ) (f : (X → Fin 2) → ℂ) : ((X ⊕ Fin m) → Fin 2) → ℂ :=
  fun w => if (∀ i, w (Sum.inr i) = 0) then f (fun q => w (Sum.inl q)) else 0

theorem withZeroAncilla_pure (m : ℕ) (f : (X → Fin 2) → ℂ) :
    withZeroAncilla m (Matrix.vecMulVec f (star f)) = Matrix.vecMulVec (extZ m f) (star (extZ m f)) := by
  ext x y
  unfold withZeroAncilla extZ
  simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases hx : ∀ i, x (Sum.inr i) = 0 <;> by_cases hy : ∀ i, y (Sum.inr i) = 0 <;> simp [hx, hy]

theorem dilation_pure (m : ℕ) (W : Circuit (X ⊕ Fin m)) (f : (X → Fin 2) → ℂ) :
    dilationChannel W (Matrix.vecMulVec f (star f)) =
      traceAncilla m (Matrix.vecMulVec (W.unitary *ᵥ extZ m f) (star (W.unitary *ᵥ extZ m f))) := by
  unfold dilationChannel
  rw [withZeroAncilla_pure, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- column of `v` at ancilla configuration `z`. -/
def col (m : ℕ) (v : ((X ⊕ Fin m) → Fin 2) → ℂ) (z : Fin m → Fin 2) : (X → Fin 2) → ℂ :=
  fun x => v (Sum.elim x z)

theorem fid_trace (m : ℕ) (ψ : (X → Fin 2) → ℂ) (v : ((X ⊕ Fin m) → Fin 2) → ℂ) :
    (Matrix.vecMulVec ψ (star ψ) * traceAncilla m (Matrix.vecMulVec v (star v))).trace.re =
      ∑ z, ‖star ψ ⬝ᵥ col m v z‖ ^ 2 := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  have h : ψ ⬝ᵥ (star ψ ᵥ* traceAncilla m (Matrix.vecMulVec v (star v))) =
      ∑ z, (star ψ ⬝ᵥ col m v z) * star (star ψ ⬝ᵥ col m v z) := by
    simp only [dotProduct, Matrix.vecMul, traceAncilla, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      col, star_sum, star_mul', star_star]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

theorem col_embed1 (m : ℕ) (v : ((X ⊕ Fin m) → Fin 2) → ℂ) (q : X) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hv : embed1 (Sum.inl q) P *ᵥ v = v) (z : Fin m → Fin 2) :
    embed1 q P *ᵥ col m v z = col m v z := by
  funext x
  rw [embed1_mulVec]
  have := congrFun hv (Sum.elim x z)
  rw [embed1_mulVec] at this
  unfold col
  rw [← this]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  congr 2
  funext w
  cases w with
  | inl r =>
    by_cases hr : r = q
    · subst hr; simp
    · simp [Function.update_of_ne hr, Function.update_of_ne (show (Sum.inl r : X ⊕ Fin m) ≠ Sum.inl q from
        fun h => hr (Sum.inl_injective h))]
  | inr i => simp

theorem transfer (q : X) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : Pᴴ = P) (ψ c : (X → Fin 2) → ℂ)
    (hc : embed1 q P *ᵥ c = c) : star ψ ⬝ᵥ c = star (embed1 q P *ᵥ ψ) ⬝ᵥ c := by
  conv_lhs => rw [← hc]
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, embed1_conjTranspose, hP]

end Out

end L7

namespace L7
open L9

section Pairs
variable {L : ℕ}

def prodV (G : Fin L → Fin 2 → Fin 2 → ℂ) : (Fin L × Fin 2 → Fin 2) → ℂ :=
  fun x => ∏ j, G j (x (j, 0)) (x (j, 1))

def modG (P : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) (H : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  if k = 0 then fun c0 c1 => ∑ b, P c0 b * H b c1 else fun c0 c1 => ∑ b, P c1 b * H c0 b

theorem apply1 (G : Fin L → Fin 2 → Fin 2 → ℂ) (j₀ : Fin L) (k : Fin 2) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 (j₀, k) P *ᵥ prodV G = prodV (Function.update G j₀ (modG P k (G j₀))) := by
  funext x
  rw [embed1_mulVec]
  unfold prodV
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  rw [Function.update_self]
  have hrest : ∀ b : Fin 2, ∏ j ∈ Finset.univ, G j (Function.update x (j₀, k) b (j, 0))
      (Function.update x (j₀, k) b (j, 1)) =
      G j₀ (Function.update x (j₀, k) b (j₀, 0)) (Function.update x (j₀, k) b (j₀, 1)) *
        ∏ j ∈ Finset.univ.erase j₀, G j (x (j, 0)) (x (j, 1)) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j₀ := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne (fun h => hj' (congrArg Prod.fst h)),
      Function.update_of_ne (fun h => hj' (congrArg Prod.fst h))]
  have hrest2 : ∏ j ∈ Finset.univ.erase j₀, Function.update G j₀ (modG P k (G j₀)) j (x (j, 0)) (x (j, 1)) =
      ∏ j ∈ Finset.univ.erase j₀, G j (x (j, 0)) (x (j, 1)) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hrest, ← mul_assoc]
  rw [hrest2, ← Finset.sum_mul]
  congr 1
  unfold modG
  fin_cases k
  · simp only [Fin.zero_eta, if_true]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [Function.update_self]
  · simp only [Fin.mk_one, one_ne_zero, if_false]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [Function.update_self]

theorem normsq_prodV (G : Fin L → Fin 2 → Fin 2 → ℂ) :
    ∑ x, ‖prodV G x‖ ^ 2 = ∏ j, ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖G j c0 c1‖ ^ 2 := by
  unfold prodV
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.sum_equiv (Equiv.curry (Fin L) (Fin 2) (Fin 2)).symm
    (fun y : Fin L → Fin 2 → Fin 2 => ∏ j, ‖G j (y j 0) (y j 1)‖ ^ 2)
    (fun x : Fin L × Fin 2 → Fin 2 => ∏ j, ‖G j (x (j, 0)) (x (j, 1))‖ ^ 2) (fun y => rfl)]
  rw [← Fintype.prod_sum (fun j (c : Fin 2 → Fin 2) => ‖G j (c 0) (c 1)‖ ^ 2)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin 2)).symm (fun p : Fin 2 × Fin 2 => ‖G j p.1 p.2‖ ^ 2)
    (fun c : Fin 2 → Fin 2 => ‖G j (c 0) (c 1)‖ ^ 2) (fun p => by simp [piFinTwoEquiv])]
  rw [Fintype.sum_prod_type]

end Pairs

end L7

namespace L7
open L9

section TwoQ
variable {L : ℕ}

theorem conj_exp_neg_I' (x : ℝ) : star (Complex.exp (-(Complex.I * (x : ℂ)))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

noncomputable def Psi (a : ℝ) : Fin 2 → Fin 2 → ℂ :=
  fun b c => (1 / 2 : ℂ) * (if b = 1 ∧ c = 1 then Complex.exp (-(Complex.I * (a : ℂ))) else 1)

theorem norm_one_add_exp (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) :
    ‖1 + (starRingEnd ℂ) (Complex.exp (-(Complex.I * (a : ℂ))))‖ = 2 * Real.cos (a / 2) := by
  have he : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (a : ℂ)))) = Complex.exp (Complex.I * (a : ℂ)) := by
    have := conj_exp_neg_I' a; rw [Complex.star_def] at this; exact this
  rw [he]
  have hc : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsq : ‖1 + Complex.exp (Complex.I * (a : ℂ))‖ ^ 2 = (2 * Real.cos (a / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.exp_mul_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
    have h2 := Real.cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at h2
    have h3 := Real.sin_sq_add_cos_sq a
    nlinarith [h2, h3]
  have h0 : 0 ≤ ‖1 + Complex.exp (Complex.I * (a : ℂ))‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖1 + Complex.exp (Complex.I * (a : ℂ))‖ - 2 * Real.cos (a / 2)),
    sq_nonneg (‖1 + Complex.exp (Complex.I * (a : ℂ))‖ + 2 * Real.cos (a / 2))]

theorem core2 (u w e : ℂ) (huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1) (he : ‖e‖ = 1) (t : ℝ)
    (ht : ‖1 + (starRingEnd ℂ) e‖ = t) :
    ‖(1 / 2 : ℂ) * (u + w)‖ ^ 2 + ‖(1 / 2 : ℂ) * (u + w * e)‖ ^ 2 ≤ (1 + t / 2) / 2 := by
  have h1 : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (u * (starRingEnd ℂ) w).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have h2 : ‖u + w * e‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (u * (starRingEnd ℂ) (w * e)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq e, he]; ring
  have h3 : (u * (starRingEnd ℂ) w).re + (u * (starRingEnd ℂ) (w * e)).re =
      (u * (starRingEnd ℂ) w * (1 + (starRingEnd ℂ) e)).re := by
    rw [map_mul, ← Complex.add_re]; ring_nf
  have h4 : (u * (starRingEnd ℂ) w * (1 + (starRingEnd ℂ) e)).re ≤ ‖u‖ * ‖w‖ * t := by
    refine le_trans (Complex.re_le_norm _) (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, ht]
  have h5 : 2 * (‖u‖ * ‖w‖) ≤ 1 := by nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have ht0 : 0 ≤ t := by rw [← ht]; exact norm_nonneg _
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h1, h2]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  nlinarith [mul_le_mul_of_nonneg_right h5 ht0]

theorem pair_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) (φ : Fin 2 → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (k : Fin 2) :
    ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖modG (Matrix.vecMulVec φ (star φ)) k (Psi a) c0 c1‖ ^ 2 ≤
      (1 + Real.cos (a / 2)) / 2 := by
  have hφ' : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1 := by
    have := congrArg Complex.re hφ
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.one_re] at this
    have e0 : (star (φ 0) * φ 0).re = ‖φ 0‖ ^ 2 := by rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have e1 : (star (φ 1) * φ 1).re = ‖φ 1‖ ^ 2 := by rw [Complex.star_def, Complex.conj_mul']; norm_cast
    linarith
  set e := Complex.exp (-(Complex.I * (a : ℂ))) with hedef
  have he : ‖e‖ = 1 := by rw [hedef, Complex.norm_exp]; simp
  have ht := norm_one_add_exp a ha0 ha1
  rw [← hedef] at ht
  set u := (starRingEnd ℂ) (φ 0)
  set w := (starRingEnd ℂ) (φ 1)
  have huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1 := by simp only [u, w, Complex.norm_conj]; exact hφ'
  have hc := core2 u w e huw he _ ht
  have hval : (1 + 2 * Real.cos (a / 2) / 2) / 2 = (1 + Real.cos (a / 2)) / 2 := by ring
  rw [hval] at hc
  set α : Fin 2 → ℂ := fun c => (1 / 2 : ℂ) * (u + w * (if c = 1 then e else 1)) with hα
  have key : ∀ c0 c1 : Fin 2, modG (Matrix.vecMulVec φ (star φ)) k (Psi a) c0 c1 =
      φ (if k = 0 then c0 else c1) * α (if k = 0 then c1 else c0) := by
    intro c0 c1
    unfold modG Psi
    simp only [hα, u, w]
    fin_cases k <;> fin_cases c0 <;> fin_cases c1 <;>
      simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, hedef] <;> ring
  simp_rw [key, norm_mul, mul_pow]
  have hφs : ∑ c : Fin 2, ‖φ c‖ ^ 2 = 1 := by rw [Fin.sum_univ_two]; exact hφ'
  have hαs : ∑ c : Fin 2, ‖α c‖ ^ 2 = ‖(1 / 2 : ℂ) * (u + w)‖ ^ 2 + ‖(1 / 2 : ℂ) * (u + w * e)‖ ^ 2 := by
    rw [Fin.sum_univ_two]; simp [hα]
  by_cases hk : k = 0
  · simp only [hk, if_true]
    rw [← Finset.sum_mul_sum, hφs, hαs, one_mul]; exact hc
  · simp only [hk, if_false]
    rw [Finset.sum_comm, ← Finset.sum_mul_sum, hφs, hαs, one_mul]; exact hc

end TwoQ

end L7

namespace L7
open L9

section FidW
variable {L : ℕ}

noncomputable def inX (L : ℕ) : (Fin L × Fin 2 → Fin 2) → ℂ := fun _ => ((2 : ℂ) ^ L)⁻¹

theorem extZ_normsq {X : Type} [Fintype X] [DecidableEq X] (m : ℕ) (f : (X → Fin 2) → ℂ) :
    ∑ w, ‖extZ m f w‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X (Fin m) (Fin 2)).symm
    (fun p : (X → Fin 2) × (Fin m → Fin 2) => ‖extZ m f (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (0 : Fin m → Fin 2)]
  · unfold extZ; simp
  · intro z _ hz
    unfold extZ
    have : ¬ ∀ i, (Sum.elim x z : X ⊕ Fin m → Fin 2) (Sum.inr i) = 0 := by
      intro h; apply hz; funext i; simpa using h i
    rw [if_neg this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem inX_normsq : ∑ x, ‖inX L x‖ ^ 2 = 1 := by
  unfold inX
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  rw [norm_inv, norm_pow, Complex.norm_ofNat]
  push_cast
  rw [inv_pow, ← pow_mul, pow_mul']
  field_simp

theorem normsq_unitary {Y : Type} [Fintype Y] [DecidableEq Y] (U : Op Y)
    (hU : U ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ) (f : (Y → Fin 2) → ℂ) :
    ∑ w, ‖(U *ᵥ f) w‖ ^ 2 = ∑ w, ‖f w‖ ^ 2 := by
  have h : star (U *ᵥ f) ⬝ᵥ (U *ᵥ f) = star f ⬝ᵥ f := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec]
  have hr := congrArg Complex.re h
  simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hr
  have e : ∀ g : (Y → Fin 2) → ℂ, ∀ w, (star (g w) * g w).re = ‖g w‖ ^ 2 := by
    intro g w; rw [Complex.star_def, Complex.conj_mul']; norm_cast
  simp only [e] at hr
  exact hr

theorem bessel {X : Type} [Fintype X] [DecidableEq X] (m : ℕ) (ψ : (X → Fin 2) → ℂ)
    (v : ((X ⊕ Fin m) → Fin 2) → ℂ) :
    ∑ z, ‖star ψ ⬝ᵥ col m v z‖ ^ 2 ≤ (∑ x, ‖ψ x‖ ^ 2) * ∑ w, ‖v w‖ ^ 2 := by
  have hz : ∀ z, ‖star ψ ⬝ᵥ col m v z‖ ^ 2 ≤ (∑ x, ‖ψ x‖ ^ 2) * ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    intro z
    have h1 : ‖star ψ ⬝ᵥ col m v z‖ ≤ ∑ x, ‖ψ x‖ * ‖v (Sum.elim x z)‖ := by
      refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Pi.star_apply, norm_mul, norm_star]; rfl
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖ψ x‖) (fun x => ‖v (Sum.elim x z)‖)
    have h0 : 0 ≤ ‖star ψ ⬝ᵥ col m v z‖ := norm_nonneg _
    calc ‖star ψ ⬝ᵥ col m v z‖ ^ 2 ≤ (∑ x, ‖ψ x‖ * ‖v (Sum.elim x z)‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ _ := h2
  have hsplit : ∑ w, ‖v w‖ ^ 2 = ∑ z, ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X (Fin m) (Fin 2)).symm
      (fun p : (X → Fin 2) × (Fin m → Fin 2) => ‖v (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit, Finset.mul_sum]
  exact Finset.sum_le_sum (fun z _ => hz z)

end FidW

end L7

namespace L7
open L9

section FidW2
variable {L : ℕ}

theorem vmv_herm (φ : Fin 2 → ℂ) : (Matrix.vecMulVec φ (star φ))ᴴ = Matrix.vecMulVec φ (star φ) := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

theorem transfer_D (m : ℕ) (v : ((Fin L × Fin 2 ⊕ Fin m) → Fin 2) → ℂ) (k : Fin L → Fin 2)
    (φ : Fin L → Fin 2 → ℂ) (G : Fin L → Fin 2 → Fin 2 → ℂ) (z : Fin m → Fin 2) :
    ∀ D : Finset (Fin L), (∀ j ∈ D, embed1 (Sum.inl (j, k j)) (Matrix.vecMulVec (φ j) (star (φ j))) *ᵥ v = v) →
      star (prodV G) ⬝ᵥ col m v z = star (prodV (fun j => if j ∈ D then
        modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (G j) else G j)) ⬝ᵥ col m v z := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert j D hj ih =>
    intro hv
    rw [ih (fun i hi => hv i (Finset.mem_insert_of_mem hi))]
    have hc := col_embed1 m v (j, k j) _ (hv j (Finset.mem_insert_self j D)) z
    rw [transfer (j, k j) _ (vmv_herm (φ j)) _ _ hc, apply1]
    have hG : Function.update (fun i => if i ∈ D then modG (Matrix.vecMulVec (φ i) (star (φ i))) (k i) (G i) else G i) j
        (modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j)
          (if j ∈ D then modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (G j) else G j)) =
        (fun i => if i ∈ insert j D then modG (Matrix.vecMulVec (φ i) (star (φ i))) (k i) (G i) else G i) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · rw [Function.update_of_ne hij]; simp [hij]
    rw [hG]

theorem init_inv (m : ℕ) (U : Finset (Fin L × Fin 2 ⊕ Fin m)) (hU : ∀ q ∈ U, ∃ x0, q = Sum.inl x0) :
    Inv U (extZ m (inX L)) := by
  intro q hq
  obtain ⟨x0, rfl⟩ := hU q hq
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hr
  have hrr : r * star r = 1 / 2 := sqrt2_inv_sq
  refine ⟨fun _ => r, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
    rw [mul_comm (star r) r, hrr]; norm_num
  · funext w
    rw [embed1_mulVec]
    have hf : ∀ b : Fin 2, extZ m (inX L) (Function.update w (Sum.inl x0) b) = extZ m (inX L) w := by
      intro b
      unfold extZ inX
      have : (∀ i, Function.update w (Sum.inl x0) b (Sum.inr i) = 0) ↔ (∀ i, w (Sum.inr i) = 0) := by
        constructor
        · intro h i; have := h i; rwa [Function.update_of_ne (by simp)] at this
        · intro h i; rw [Function.update_of_ne (by simp)]; exact h i
      simp only [this]
    simp only [hf, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Fin.sum_univ_two, ← add_mul, hrr]
    ring

noncomputable def psiP (a : Fin L → ℝ) : (Fin L × Fin 2 → Fin 2) → ℂ := prodV (fun j => Psi (a j))

theorem Psi_normsq (a : ℝ) : ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖Psi a c0 c1‖ ^ 2 = 1 := by
  unfold Psi
  simp [Fin.sum_univ_two, norm_mul, Complex.norm_exp]
  norm_num

theorem fid_circuit (a : Fin L → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ Real.pi) (m : ℕ)
    (W : Circuit (Fin L × Fin 2 ⊕ Fin m)) (D : Finset (Fin L)) (k : Fin L → Fin 2)
    (hW : ∀ g ∈ W, ∀ j ∈ D, Sum.inl (j, k j) ∉ g.support ∨ g.support = {Sum.inl (j, k j)}) :
    (Matrix.vecMulVec (psiP a) (star (psiP a)) *
      dilationChannel W (Matrix.vecMulVec (inX L) (star (inX L)))).trace.re ≤
        ∏ j ∈ D, (1 + Real.cos (a j / 2)) / 2 := by
  rw [dilation_pure, fid_trace]
  set v := W.unitary *ᵥ extZ m (inX L) with hvdef
  set U : Finset (Fin L × Fin 2 ⊕ Fin m) := D.image (fun j => Sum.inl (j, k j)) with hUdef
  have hinv : Inv U v := by
    apply inv_circuit U W
    · intro g hg q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact hW g hg j hj
    · apply init_inv m U
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨_, rfl⟩
  have hφ : ∀ j, j ∈ D → ∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧
      embed1 (Sum.inl (j, k j)) (Matrix.vecMulVec φ (star φ)) *ᵥ v = v := fun j hj =>
    hinv _ (Finset.mem_image_of_mem _ hj)
  choose! φ hφ1 hφ2 using hφ
  have htr : ∀ z, star (psiP a) ⬝ᵥ col m v z = star (prodV (fun j => if j ∈ D then
      modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (Psi (a j)) else Psi (a j))) ⬝ᵥ col m v z :=
    fun z => transfer_D m v k φ (fun j => Psi (a j)) z D hφ2
  simp_rw [htr]
  refine le_trans (bessel m _ v) ?_
  have hv1 : ∑ w, ‖v w‖ ^ 2 = 1 := by
    rw [hvdef, normsq_unitary _ (circuit_unitary W), extZ_normsq, inX_normsq]
  rw [hv1, mul_one, normsq_prodV]
  have hle : ∀ j, ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖(if j ∈ D then
      modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (Psi (a j)) else Psi (a j)) c0 c1‖ ^ 2 ≤
      (if j ∈ D then (1 + Real.cos (a j / 2)) / 2 else 1) := by
    intro j
    by_cases hj : j ∈ D
    · simp only [hj, if_true]
      exact pair_bound (a j) (ha j).1 (ha j).2 (φ j) (hφ1 j hj) (k j)
    · simp only [hj, if_false]
      exact le_of_eq (Psi_normsq (a j))
  refine le_trans (Finset.prod_le_prod (fun j _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (fun j _ => hle j)) (le_of_eq ?_)
  rw [Finset.prod_ite_mem, Finset.univ_inter]

end FidW2

end L7

namespace L7
open L9

section Final1
variable {L : ℕ}

theorem pow_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    (1 - x) ^ d ≤ 1 - min 1 (d * x) / 2 := by
  have h1 : 1 + d * x ≤ (1 + x) ^ d := one_add_mul_le_pow (by linarith) d
  have h2 : (1 - x) ^ d * (1 + x) ^ d ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
  have hy : 0 ≤ (d : ℝ) * x := by positivity
  have h4 : (1 - x) ^ d * (1 + d * x) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1 h3) h2
  rcases le_or_gt ((d : ℝ) * x) 1 with h | h
  · rw [min_eq_right h]
    nlinarith
  · rw [min_eq_left h.le]
    nlinarith

theorem x_lower (a0 : ℝ) (h0 : 0 ≤ a0) (h1 : a0 ≤ Real.pi / 2) :
    a0 ^ 2 / Real.pi ^ 2 ≤ (1 - Real.cos a0) / 2 := by
  have hcos : Real.cos a0 = 1 - 2 * Real.sin (a0 / 2) ^ 2 := by
    have h := Real.cos_two_mul (a0 / 2)
    rw [show 2 * (a0 / 2) = a0 by ring] at h
    rw [h]
    have := Real.sin_sq_add_cos_sq (a0 / 2)
    linarith
  rw [hcos]
  have hj := Real.mul_le_sin (x := a0 / 2) (by linarith) (by linarith [Real.pi_pos])
  have hpi := Real.pi_pos
  have hl : a0 / Real.pi ≤ Real.sin (a0 / 2) := by
    have : 2 / Real.pi * (a0 / 2) = a0 / Real.pi := by field_simp
    linarith
  have hl0 : 0 ≤ a0 / Real.pi := by positivity
  have hsq : (a0 / Real.pi) ^ 2 ≤ Real.sin (a0 / 2) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  rw [div_pow] at hsq
  linarith

theorem ratio_bound (a0 lam ϵ : ℝ) (ha0 : 0 < a0) (hlam : 0 ≤ lam) (hϵ : 0 < ϵ)
    (h : ϵ ≤ a0 ^ 2 + 2 * a0 * lam) : ϵ / a0 ^ 2 ≤ 2 + 16 * lam ^ 2 / ϵ := by
  have ha2 : 0 < a0 ^ 2 := by positivity
  have key : ϵ ^ 2 ≤ 2 * ϵ * a0 ^ 2 + 16 * lam ^ 2 * a0 ^ 2 := by
    rcases le_or_gt ϵ (2 * a0 ^ 2) with h1 | h1
    · nlinarith [sq_nonneg (lam * a0)]
    · have h2 : ϵ < 4 * a0 * lam := by nlinarith
      have h3 : ϵ * ϵ < (4 * a0 * lam) * (4 * a0 * lam) := mul_self_lt_mul_self hϵ.le h2
      nlinarith
  rw [div_le_iff₀ ha2]
  have e : (2 + 16 * lam ^ 2 / ϵ) * a0 ^ 2 = (2 * ϵ * a0 ^ 2 + 16 * lam ^ 2 * a0 ^ 2) / ϵ := by
    field_simp
  rw [e, le_div_iff₀ hϵ]
  nlinarith

theorem U2q_inX (a : Fin L → ℝ) : U2q a *ᵥ inX L = psiP a := by
  have hd : U2q a = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * ((1 : ℝ) : ℂ)) *
      ∑ j, ((a j : ℝ) : ℂ) * (if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0))) := by
    unfold U2q H2q
    have : ∀ j : Fin L, proj11 j = Matrix.diagonal (fun x : Fin L × Fin 2 → Fin 2 =>
        if x (j, 0) = 1 ∧ x (j, 1) = 1 then (1 : ℂ) else 0) := fun j => rfl
    simp_rw [this, smul_diag]
    rw [sum_diag, evolve_diag]
  ext x
  rw [hd, Matrix.mulVec_diagonal]
  unfold psiP prodV Psi inX
  rw [Finset.mul_sum, Complex.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm]
  congr 1
  · rw [one_div, inv_pow]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs
    · congr 1; push_cast; ring
    · simp

/-- Qubits touched by two-qubit gates. -/
def touched {Y : Type} [Fintype Y] [DecidableEq Y] : List (Gate Y) → Finset Y
  | [] => ∅
  | g :: W => (if g.support.card = 2 then g.support else ∅) ∪ touched W

theorem touched_card {Y : Type} [Fintype Y] [DecidableEq Y] (W : List (Gate Y)) :
    (touched W).card ≤ 2 * Circuit.twoQubitCount W := by
  induction W with
  | nil => simp [touched]
  | cons g W ih =>
    unfold touched Circuit.twoQubitCount
    rw [List.countP_cons]
    refine le_trans (Finset.card_union_le _ _) ?_
    unfold Circuit.twoQubitCount at ih
    by_cases h : g.support.card = 2
    · rw [if_pos h, h]; simp only [h, decide_true, if_true]; omega
    · rw [if_neg h, Finset.card_empty]; simp only [h, decide_false]; simp; omega

theorem untouched_good {Y : Type} [Fintype Y] [DecidableEq Y] (W : List (Gate Y)) (q : Y)
    (hq : q ∉ touched W) : ∀ g ∈ W, q ∉ g.support ∨ g.support = {q} := by
  induction W with
  | nil => intro g hg; simp at hg
  | cons g' W ih =>
    intro g hg
    unfold touched at hq
    rw [Finset.mem_union, not_or] at hq
    rcases List.mem_cons.mp hg with h | h
    · subst h
      by_cases hs : q ∈ g.support
      · right
        have hc : g.support.card ≠ 2 := by
          intro hc; apply hq.1; rw [if_pos hc]; exact hs
        have h1 : g.support.card = 1 := by have := g.one_le_card; have := g.card_le_two; omega
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
        rw [hb] at hs ⊢
        rw [Finset.mem_singleton.mp hs]
      · left; exact hs
    · exact ih hq.2 g h

end Final1

end L7

namespace L7
open L9

section Final2
variable {L : ℕ}

theorem head_card (K : ℕ) (hK : K ≤ L) : (Finset.univ.filter (fun j : Fin L => j.val < K)).card = K := by
  have : (Finset.univ.filter (fun j : Fin L => j.val < K)).map Fin.valEmbedding = Finset.range K := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

theorem exists_D (K : ℕ) (hKL : K ≤ L) (m : ℕ) (W : Circuit (Fin L × Fin 2 ⊕ Fin m)) (G : ℕ)
    (hG : W.twoQubitCount ≤ G) :
    ∃ D : Finset (Fin L), ∃ k : Fin L → Fin 2, (∀ j ∈ D, j.val < K) ∧ K ≤ D.card + G ∧
      (∀ g ∈ W, ∀ j ∈ D, Sum.inl (j, k j) ∉ g.support ∨ g.support = {Sum.inl (j, k j)}) := by
  set T := touched W with hT
  set D := Finset.univ.filter (fun j : Fin L => j.val < K ∧
    ((Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T ∨ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∉ T)) with hD
  set k : Fin L → Fin 2 := fun j => if (Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T then 0 else 1 with hk
  set C := Finset.univ.filter (fun j : Fin L => j.val < K ∧
    ((Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∈ T ∧ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∈ T)) with hC
  refine ⟨D, k, fun j hj => (Finset.mem_filter.mp hj).2.1, ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin L => j.val < K))
      (fun j => (Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T ∨ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∉ T)
    rw [head_card K hKL, Finset.filter_filter, Finset.filter_filter] at hsplit
    have hCeq : Finset.univ.filter (fun j : Fin L => j.val < K ∧
        ¬ ((Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T ∨ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∉ T)) = C := by
      rw [hC]; congr 1; funext j; simp only [not_or, not_not]
    rw [hCeq, ← hD] at hsplit
    have h2C : 2 * C.card ≤ T.card := by
      have : (C ×ˢ (Finset.univ : Finset (Fin 2))).card ≤ T.card := by
        apply Finset.card_le_card_of_injOn (fun p => (Sum.inl (p.1, p.2) : Fin L × Fin 2 ⊕ Fin m))
        · intro p hp
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hC, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe]
          rcases Fin.exists_fin_two.mp ⟨p.2, rfl⟩ with h | h
          · rw [h]; exact hp.1.2.1
          · rw [h]; exact hp.1.2.2
        · intro p _ q _ hpq
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hpq
          exact Prod.ext hpq.1 hpq.2
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
      linarith
    have hTc := touched_card W
    rw [← hT] at hTc
    omega
  · intro g hg j hj
    have hj' := (Finset.mem_filter.mp hj).2.2
    have hnot : (Sum.inl (j, k j) : Fin L × Fin 2 ⊕ Fin m) ∉ T := by
      simp only [hk]
      by_cases h0 : (Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T
      · rw [if_pos h0]; exact h0
      · rw [if_neg h0]; rcases hj' with h | h
        · exact absurd h h0
        · exact h
    exact untouched_good W _ hnot g hg

theorem dil_props (m : ℕ) (W : Circuit (Fin L × Fin 2 ⊕ Fin m)) :
    (dilationChannel W (Matrix.vecMulVec (inX L) (star (inX L)))).PosSemidef ∧
      (dilationChannel W (Matrix.vecMulVec (inX L) (star (inX L)))).trace = 1 := by
  rw [dilation_pure]
  set v := W.unitary *ᵥ extZ m (inX L) with hvdef
  have hsum : traceAncilla m (Matrix.vecMulVec v (star v)) =
      ∑ z, Matrix.vecMulVec (col m v z) (star (col m v z)) := by
    ext x y
    simp [traceAncilla, Matrix.sum_apply, Matrix.vecMulVec_apply, col]
  rw [hsum]
  refine ⟨Matrix.posSemidef_sum _ (fun z _ => Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
  rw [Matrix.trace_sum]
  have hv1 : ∑ w, ‖v w‖ ^ 2 = 1 := by
    rw [hvdef, normsq_unitary _ (circuit_unitary W), extZ_normsq, inX_normsq]
  have hsplit : ∑ w, ‖v w‖ ^ 2 = ∑ z, ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin L × Fin 2) (Fin m) (Fin 2)).symm
      (fun p : (Fin L × Fin 2 → Fin 2) × (Fin m → Fin 2) => ‖v (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ z, (Matrix.vecMulVec (col m v z) (star (col m v z))).trace = ((∑ x, ‖v (Sum.elim x z)‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Matrix.trace_vecMulVec]
    simp only [dotProduct, col, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [this]
  rw [← Complex.ofReal_sum, ← hsplit, hv1, Complex.ofReal_one]

end Final2

end L7

namespace L6
open L9 L7

section Fact
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def TrivOn (U : Finset Y) (R : Op Y) : Prop :=
  (∀ x y : Y → Fin 2, (∃ q ∈ U, x q ≠ y q) → R x y = 0) ∧
  (∀ x y x' y' : Y → Fin 2, (∀ q, q ∉ U → x q = x' q) → (∀ q, q ∉ U → y q = y' q) →
     (∀ q ∈ U, x q = y q) → (∀ q ∈ U, x' q = y' q) → R x y = R x' y')

def embU (U : Finset Y) (V : Y → Matrix (Fin 2) (Fin 2) ℂ) : Op Y :=
  Matrix.of fun x y => if (∀ r, r ∉ U → x r = y r) then ∏ q ∈ U, V q (x q) (y q) else 0

theorem trivOn_one (U : Finset Y) : TrivOn U (1 : Op Y) := by
  constructor
  · intro x y ⟨q, _, hq⟩
    rw [Matrix.one_apply_ne]
    intro h; exact hq (by rw [h])
  · intro x y x' y' hx hy hxy hxy'
    have key : x = y ↔ x' = y' := by
      constructor
      · intro h; funext q; by_cases hq : q ∈ U
        · exact hxy' q hq
        · rw [← hx q hq, ← hy q hq, h]
      · intro h; funext q; by_cases hq : q ∈ U
        · exact hxy q hq
        · rw [hx q hq, hy q hq, h]
    by_cases h : x = y
    · rw [h, Matrix.one_apply_eq, key.mp h, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun h' => h (key.mpr h'))]

theorem fin2_shift (a b c : Fin 2) : a + c - b = c ↔ a = b := by
  revert a b c; decide

def shiftE (U : Finset Y) (d : Y → Fin 2) : (Y → Fin 2) ≃ (Y → Fin 2) where
  toFun z := fun q => if q ∈ U then z q + d q else z q
  invFun z := fun q => if q ∈ U then z q - d q else z q
  left_inv z := by funext q; by_cases h : q ∈ U <;> simp [h]
  right_inv z := by funext q; by_cases h : q ∈ U <;> simp [h]

theorem trivOn_mul (U : Finset Y) (R G : Op Y) (hR : TrivOn U R) (hG : TrivOn U G) : TrivOn U (R * G) := by
  constructor
  · intro x y ⟨q, hqU, hq⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases hz : x q = z q
    · rw [hG.1 z y ⟨q, hqU, fun h => hq (hz.trans h)⟩, mul_zero]
    · rw [hR.1 x z ⟨q, hqU, hz⟩, zero_mul]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    set β := shiftE U (fun q => x' q - x q) with hβ
    rw [← Equiv.sum_comp β (fun z => R x' z * G z y')]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hβU : ∀ q ∈ U, β z q = z q + (x' q - x q) := fun q hq => by simp [hβ, shiftE, hq]
    have hβn : ∀ q, q ∉ U → β z q = z q := fun q hq => by simp [hβ, shiftE, hq]
    by_cases hA : ∀ q ∈ U, x q = z q
    · have h1 : R x z = R x' (β z) := by
        refine hR.2 x z x' (β z) hx (fun q hq => (hβn q hq).symm) hA (fun q hq => ?_)
        rw [hβU q hq, ← hA q hq]; abel
      have h2 : G z y = G (β z) y' := by
        refine hG.2 z y (β z) y' (fun q hq => (hβn q hq).symm) hy (fun q hq => (hA q hq).symm.trans (hxy q hq))
          (fun q hq => ?_)
        rw [hβU q hq, ← hA q hq, ← hxy' q hq]; abel
      rw [h1, h2]
    · push Not at hA
      obtain ⟨q, hqU, hq⟩ := hA
      have h1 : R x z = 0 := hR.1 x z ⟨q, hqU, hq⟩
      have h2 : R x' (β z) = 0 := by
        refine hR.1 x' (β z) ⟨q, hqU, fun h => hq ?_⟩
        rw [hβU q hqU] at h
        exact ((fin2_shift (z q) (x q) (x' q)).mp (by rw [add_sub_assoc]; exact h.symm)).symm
      rw [h1, h2, zero_mul, zero_mul]

theorem trivOn_embedOp (U : Finset Y) (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ)
    (hS : ∀ q ∈ U, q ∉ S) : TrivOn U (embedOp S u) := by
  constructor
  · intro x y ⟨q, hqU, hq⟩
    unfold embedOp
    rw [Matrix.of_apply, if_neg (fun h => hq (h q (hS q hqU)))]
  · intro x y x' y' hx hy hxy hxy'
    unfold embedOp
    simp only [Matrix.of_apply]
    have hc : (∀ q, q ∉ S → x q = y q) ↔ (∀ q, q ∉ S → x' q = y' q) := by
      constructor
      · intro h q hq
        by_cases hqU : q ∈ U
        · exact hxy' q hqU
        · rw [← hx q hqU, ← hy q hqU]; exact h q hq
      · intro h q hq
        by_cases hqU : q ∈ U
        · exact hxy q hqU
        · rw [hx q hqU, hy q hqU]; exact h q hq
    have hxS : (fun r : S => x r) = (fun r : S => x' r) := by
      funext r; exact hx r (fun h => hS r h r.2)
    have hyS : (fun r : S => y r) = (fun r : S => y' r) := by
      funext r; exact hy r (fun h => hS r h r.2)
    by_cases h : ∀ q, q ∉ S → x q = y q
    · rw [if_pos h, if_pos (hc.mp h), hxS, hyS]
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem trivOn_comm (U : Finset Y) (R : Op Y) (hR : TrivOn U R) (q : Y) (hq : q ∈ U)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : R * embed1 q M = embed1 q M * R := by
  ext x y
  rw [mul_embed1_apply, embed1_mul_apply]
  rw [Finset.sum_eq_single (x q), Finset.sum_eq_single (y q)]
  · rw [mul_comm]
    congr 1
    by_cases hA : ∀ p ∈ U, p ≠ q → x p = y p
    · refine hR.2 x (Function.update y q (x q)) (Function.update x q (y q)) y
        (fun p hp => by rw [Function.update_of_ne (fun h => hp (by rw [h]; exact hq))])
        (fun p hp => by rw [Function.update_of_ne (fun h => hp (by rw [h]; exact hq))])
        (fun p hp => ?_) (fun p hp => ?_)
      · by_cases hpq : p = q
        · subst hpq; simp
        · rw [Function.update_of_ne hpq]; exact hA p hp hpq
      · by_cases hpq : p = q
        · subst hpq; simp
        · rw [Function.update_of_ne hpq]; exact hA p hp hpq
    · push Not at hA
      obtain ⟨p, hpU, hpq, hp⟩ := hA
      rw [hR.1 _ _ ⟨p, hpU, by rw [Function.update_of_ne hpq]; exact hp⟩,
        hR.1 _ _ ⟨p, hpU, by rw [Function.update_of_ne hpq]; exact hp⟩]
  · intro b _ hb
    rw [hR.1 _ _ ⟨q, hq, by simp; first | exact hb | exact Ne.symm hb⟩]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [hR.1 _ _ ⟨q, hq, by simp; first | exact hb | exact Ne.symm hb⟩]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

end Fact

end L6

namespace L6
open L9 L7

section Fact2
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem embU_mul_embed1 (U : Finset Y) (V : Y → Matrix (Fin 2) (Fin 2) ℂ) (q : Y) (hq : q ∈ U)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embU U V * embed1 q M = embU U (Function.update V q (V q * M)) := by
  ext x y
  rw [mul_embed1_apply]
  unfold embU
  simp only [Matrix.of_apply]
  have hcond : ∀ b : Fin 2, (∀ r, r ∉ U → x r = Function.update y q b r) ↔ (∀ r, r ∉ U → x r = y r) := by
    intro b; constructor
    · intro h r hr; have := h r hr; rwa [Function.update_of_ne (fun h' => hr (by rw [h']; exact hq))] at this
    · intro h r hr; rw [Function.update_of_ne (fun h' => hr (by rw [h']; exact hq))]; exact h r hr
  by_cases h : ∀ r, r ∉ U → x r = y r
  · simp only [hcond, if_pos h]
    rw [← Finset.mul_prod_erase U _ hq, Function.update_self]
    have hrest : ∀ b : Fin 2, ∏ p ∈ U, V p (x p) (Function.update y q b p) =
        V q (x q) b * ∏ p ∈ U.erase q, V p (x p) (y p) := by
      intro b
      rw [← Finset.mul_prod_erase U _ hq, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    have hrest2 : ∏ p ∈ U.erase q, Function.update V q (V q * M) p (x p) (y p) =
        ∏ p ∈ U.erase q, V p (x p) (y p) := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    simp_rw [hrest]
    rw [hrest2, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  · simp only [hcond, if_neg h, zero_mul, Finset.sum_const_zero]

theorem embU_one (U : Finset Y) : embU U (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  unfold embU
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases h : ∀ r, r ∉ U → x r = y r
    · rw [if_pos h]
      obtain ⟨q, hq⟩ : ∃ q, x q ≠ y q := by
        by_contra hc; push Not at hc; exact hxy (funext hc)
      have hqU : q ∈ U := by by_contra hqU; exact hq (h q hqU)
      exact Finset.prod_eq_zero hqU (by simp [hq])
    · rw [if_neg h]

theorem circuit_fact (U : Finset Y) (W : Circuit Y)
    (hW : ∀ g ∈ W, ∀ q ∈ U, q ∉ g.support ∨ g.support = {q}) :
    ∃ V : Y → Matrix (Fin 2) (Fin 2) ℂ, ∃ R : Op Y, TrivOn U R ∧ W.unitary = embU U V * R := by
  induction W with
  | nil =>
    refine ⟨fun _ => 1, 1, trivOn_one U, ?_⟩
    rw [embU_one, Matrix.mul_one]; rfl
  | cons g W ih =>
    obtain ⟨V, R, hR, hWR⟩ := ih (fun g' hg' => hW g' (List.mem_cons_of_mem g hg'))
    rw [unitary_cons, hWR]
    by_cases h : ∃ q ∈ U, q ∈ g.support
    · obtain ⟨q, hqU, hqS⟩ := h
      rcases hW g List.mem_cons_self q hqU with h1 | h1
      · exact absurd hqS h1
      · have hop : g.op = embed1 q (u1 g.support g.u) := embedOp_single q g.support h1 g.u
        refine ⟨Function.update V q (V q * u1 g.support g.u), R, hR, ?_⟩
        rw [hop, Matrix.mul_assoc, trivOn_comm U R hR q hqU, ← Matrix.mul_assoc, embU_mul_embed1 U V q hqU]
    · push Not at h
      refine ⟨V, R * g.op, trivOn_mul U R g.op hR (trivOn_embedOp U g.support g.u h), ?_⟩
      rw [Matrix.mul_assoc]

def mrg (U : Finset Y) (u t : Y → Fin 2) : Y → Fin 2 := fun q => if q ∈ U then t q else u q

theorem fact_apply (U : Finset Y) (V : Y → Matrix (Fin 2) (Fin 2) ℂ) (R : Op Y) (hR : TrivOn U R)
    (u t : Y → Fin 2) :
    (embU U V * R) u t = (∏ q ∈ U, V q (u q) (t q)) * R (mrg U u t) t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (mrg U u t)]
  · unfold embU
    rw [Matrix.of_apply, if_pos (fun r hr => by simp [mrg, hr])]
    congr 1
    refine Finset.prod_congr rfl (fun q hq => ?_)
    simp [mrg, hq]
  · intro u' _ hu'
    by_cases h1 : ∀ r, r ∉ U → u r = u' r
    · have : ∃ q ∈ U, u' q ≠ t q := by
        by_contra hc; push Not at hc
        apply hu'; funext q; by_cases hq : q ∈ U
        · simp [mrg, hq, hc q hq]
        · simp [mrg, hq, h1 q hq]
      rw [hR.1 u' t this, mul_zero]
    · unfold embU; rw [Matrix.of_apply, if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Fact2

end L6

namespace L6
open L9 L7

section GFun
variable {L : ℕ}

abbrev QX (L : ℕ) := Fin L × Fin 2

def extw (m : ℕ) (w : QX L → Fin 2) : (QX L ⊕ Fin m) → Fin 2 := Sum.elim w 0

/-- The off-diagonal amplitude `g(w) = ⟨w| E(|w⟩⟨0|) |0⟩` of a dilation. -/
noncomputable def gW (m : ℕ) (W : Circuit (QX L ⊕ Fin m)) (w : QX L → Fin 2) : ℂ :=
  ∑ z : Fin m → Fin 2, star (W.unitary (Sum.elim 0 z) (extw m 0)) * W.unitary (Sum.elim w z) (extw m w)

def Uin (m : ℕ) (UX : Finset (QX L)) : Finset (QX L ⊕ Fin m) := UX.map ⟨Sum.inl, Sum.inl_injective⟩

/-- pairs with at least one qubit outside `UX` -/
def tau (UX : Finset (QX L)) : Finset (Fin L) := Finset.univ.filter (fun j => (j, 0) ∉ UX ∨ (j, 1) ∉ UX)

def zz (a b : Fin 2) (S : Finset (Fin L)) : QX L → Fin 2 :=
  fun p => if p.1 ∈ S then (if p.2 = 0 then a else b) else 0

theorem gW_fact (m : ℕ) (W : Circuit (QX L ⊕ Fin m)) (UX : Finset (QX L)) (V : (QX L ⊕ Fin m) → Matrix (Fin 2) (Fin 2) ℂ)
    (R : Op (QX L ⊕ Fin m)) (hR : TrivOn (Uin m UX) R) (hW : W.unitary = embU (Uin m UX) V * R) (w : QX L → Fin 2) :
    gW m W w = (∏ q ∈ Uin m UX, star (V q 0 0)) * (∏ q ∈ Uin m UX, V q (extw m w q) (extw m w q)) *
      ∑ z : Fin m → Fin 2, star (R (mrg (Uin m UX) (Sum.elim 0 z) (extw m 0)) (extw m 0)) *
        R (mrg (Uin m UX) (Sum.elim w z) (extw m w)) (extw m w) := by
  unfold gW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have h1 : ∀ q ∈ Uin m UX, (Sum.elim (0 : QX L → Fin 2) z : QX L ⊕ Fin m → Fin 2) q = 0 := by
    intro q hq
    unfold Uin at hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq
    rfl
  have h0 : ∀ q ∈ Uin m UX, extw m (0 : QX L → Fin 2) q = 0 := by
    intro q hq
    unfold Uin at hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq
    rfl
  have h2 : ∀ q ∈ Uin m UX, (Sum.elim w z : QX L ⊕ Fin m → Fin 2) q = extw m w q := by
    intro q hq
    unfold Uin at hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq
    rfl
  have e0 : W.unitary (Sum.elim 0 z) (extw m 0) = (∏ q ∈ Uin m UX, V q 0 0) *
      R (mrg (Uin m UX) (Sum.elim 0 z) (extw m 0)) (extw m 0) := by
    rw [hW, fact_apply _ V R hR]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by rw [h1 q hq, h0 q hq])
  have ew : W.unitary (Sum.elim w z) (extw m w) = (∏ q ∈ Uin m UX, V q (extw m w q) (extw m w q)) *
      R (mrg (Uin m UX) (Sum.elim w z) (extw m w)) (extw m w) := by
    rw [hW, fact_apply _ V R hR]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by rw [h2 q hq])
  rw [e0, ew, star_mul', star_prod]
  ring

noncomputable def Hh (m : ℕ) (UX : Finset (QX L)) (R : Op (QX L ⊕ Fin m)) (w : QX L → Fin 2) : ℂ :=
  ∑ z : Fin m → Fin 2, star (R (mrg (Uin m UX) (Sum.elim 0 z) (extw m 0)) (extw m 0)) *
    R (mrg (Uin m UX) (Sum.elim w z) (extw m w)) (extw m w)

theorem Hh_off (m : ℕ) (UX : Finset (QX L)) (R : Op (QX L ⊕ Fin m)) (hR : TrivOn (Uin m UX) R)
    (w w' : QX L → Fin 2) (h : ∀ p, p ∉ UX → w p = w' p) : Hh m UX R w = Hh m UX R w' := by
  unfold Hh
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1
  apply hR.2
  · intro q hq
    cases q with
    | inl p =>
      have hp : p ∉ UX := fun hp => hq (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [mrg, hq, h p hp]
    | inr i => simp [mrg, hq]
  · intro q hq
    cases q with
    | inl p =>
      have hp : p ∉ UX := fun hp => hq (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [extw, h p hp]
    | inr i => simp [extw]
  · intro q hq; simp [mrg, hq]
  · intro q hq; simp [mrg, hq]

theorem zz_off (UX : Finset (QX L)) (a b : Fin 2) (S : Finset (Fin L)) :
    ∀ p, p ∉ UX → zz a b S p = zz a b (S ∩ tau UX) p := by
  intro p hp
  have hpt : p.1 ∈ tau UX := by
    unfold tau
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨p.2, rfl⟩ with h | h
    · left; rw [show ((p.1, 0) : QX L) = p from Prod.ext rfl h.symm]; exact hp
    · right; rw [show ((p.1, 1) : QX L) = p from Prod.ext rfl h.symm]; exact hp
  unfold zz
  simp [Finset.mem_inter, hpt]

theorem Phi_cross (m : ℕ) (UX : Finset (QX L)) (V : (QX L ⊕ Fin m) → Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin L)) :
    (∏ q ∈ Uin m UX, V q (extw m (zz 1 1 S) q) (extw m (zz 1 1 S) q)) *
      (∏ q ∈ Uin m UX, V q (extw m (zz 0 0 S) q) (extw m (zz 0 0 S) q)) =
    (∏ q ∈ Uin m UX, V q (extw m (zz 1 0 S) q) (extw m (zz 1 0 S) q)) *
      (∏ q ∈ Uin m UX, V q (extw m (zz 0 1 S) q) (extw m (zz 0 1 S) q)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  unfold Uin at hq
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq
  simp only [Function.Embedding.coeFn_mk, extw, Sum.elim_inl, zz]
  by_cases hj : p.1 ∈ S
  · simp only [hj, if_true]
    by_cases hi : p.2 = 0
    · simp [hi]
    · simp [hi]; ring
  · simp [hj]

end GFun

end L6

namespace L6
open L9 L7

section Bounds
variable {L : ℕ}

noncomputable def cap (z : ℂ) : ℂ := if ‖z‖ ≤ 2 then z else 0

theorem cap_norm (z : ℂ) : ‖cap z‖ ≤ 2 := by
  unfold cap; split_ifs with h
  · exact h
  · simp

theorem cap_le (z c : ℂ) (hc : ‖c‖ = 1) : ‖cap z - c‖ ≤ ‖z - c‖ := by
  unfold cap; split_ifs with h
  · exact le_refl _
  · push Not at h
    rw [zero_sub, norm_neg, hc]
    have := norm_sub_norm_le z c
    linarith

theorem F_bound (N D Ψ n d c : ℂ) (hN : N = Ψ * n) (hD : D = Ψ * d) (hc : ‖c‖ = 1) :
    ‖cap (n / d) - c‖ ≤ 6 * (‖N - c‖ + ‖D - 1‖) := by
  by_cases hDs : 1 / 2 ≤ ‖D‖
  · have hD0 : D ≠ 0 := by intro h; rw [h, norm_zero] at hDs; linarith
    have hΨ : Ψ ≠ 0 := by intro h; apply hD0; rw [hD, h, zero_mul]
    have hd : d ≠ 0 := by intro h; apply hD0; rw [hD, h, mul_zero]
    have hnd : n / d = N / D := by rw [hN, hD, mul_div_mul_left _ _ hΨ]
    rw [hnd]
    refine le_trans (cap_le _ c hc) ?_
    have e : N / D - c = (N - c * D) / D := by field_simp
    rw [e, norm_div]
    have h1 : ‖N - c * D‖ ≤ ‖N - c‖ + ‖D - 1‖ := by
      have : N - c * D = (N - c) + c * (1 - D) := by ring
      rw [this]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, hc, one_mul, norm_sub_rev 1 D]
    have hpos : 0 < ‖D‖ := by linarith
    rw [div_le_iff₀ hpos]
    have h0 : 0 ≤ ‖N - c‖ + ‖D - 1‖ := by positivity
    nlinarith
  · push Not at hDs
    have h1 : 1 / 2 ≤ ‖D - 1‖ := by
      have := norm_sub_norm_le 1 D
      rw [norm_one, norm_sub_rev] at this
      linarith
    have h2 : ‖cap (n / d) - c‖ ≤ 3 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [hc]; linarith [cap_norm (n / d)]
    have h3 : 0 ≤ ‖N - c‖ := norm_nonneg _
    linarith

theorem col_normsq {Y : Type} [Fintype Y] [DecidableEq Y] (U : Op Y)
    (hU : U ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ) (t : Y → Fin 2) : ∑ u, ‖U u t‖ ^ 2 = 1 := by
  have h := normsq_unitary U hU (Pi.single t 1)
  have e1 : ∀ u, (U *ᵥ Pi.single t 1) u = U u t := fun u => by rw [Matrix.mulVec_single_one]; rfl
  simp_rw [e1] at h
  rw [h]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gW_norm (m : ℕ) (W : Circuit (QX L ⊕ Fin m)) (w : QX L → Fin 2) : ‖gW m W w‖ ≤ 1 := by
  unfold gW
  have hU := circuit_unitary W
  have hc0 := col_normsq W.unitary hU (extw m 0)
  have hcw := col_normsq W.unitary hU (extw m w)
  have hsplit : ∀ t : (QX L ⊕ Fin m) → Fin 2, ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim (fun _ => 0) z) t‖ ^ 2 ≤ 1 := by
    intro t
    have hc := col_normsq W.unitary hU t
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (QX L) (Fin m) (Fin 2)).symm
      (fun p : (QX L → Fin 2) × (Fin m → Fin 2) => ‖W.unitary (Sum.elim p.1 p.2) t‖ ^ 2) _ (fun p => rfl),
      Fintype.sum_prod_type] at hc
    rw [← hc]
    exact Finset.single_le_sum (f := fun x : QX L → Fin 2 => ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim x z) t‖ ^ 2)
      (fun x _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ _)
  have hsplit2 : ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim w z) (extw m w)‖ ^ 2 ≤ 1 := by
    have hc := col_normsq W.unitary hU (extw m w)
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (QX L) (Fin m) (Fin 2)).symm
      (fun p : (QX L → Fin 2) × (Fin m → Fin 2) => ‖W.unitary (Sum.elim p.1 p.2) (extw m w)‖ ^ 2) _ (fun p => rfl),
      Fintype.sum_prod_type] at hc
    rw [← hc]
    exact Finset.single_le_sum (f := fun x : QX L → Fin 2 => ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim x z) (extw m w)‖ ^ 2)
      (fun x _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ _)
  have h0 := hsplit (extw m 0)
  have h1 : ‖∑ z : Fin m → Fin 2, star (W.unitary (Sum.elim 0 z) (extw m 0)) * W.unitary (Sum.elim w z) (extw m w)‖ ≤
      ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim 0 z) (extw m 0)‖ * ‖W.unitary (Sum.elim w z) (extw m w)‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : Fin m → Fin 2 => ‖W.unitary (Sum.elim 0 z) (extw m 0)‖)
    (fun z => ‖W.unitary (Sum.elim w z) (extw m w)‖)
  have h3 : (∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim 0 z) (extw m 0)‖ * ‖W.unitary (Sum.elim w z) (extw m w)‖) ^ 2 ≤ 1 := by
    refine le_trans h2 ?_
    have a1 : ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim 0 z) (extw m 0)‖ ^ 2 ≤ 1 := h0
    have a0 : 0 ≤ ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim 0 z) (extw m 0)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have b0 : 0 ≤ ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim w z) (extw m w)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  have h4 : 0 ≤ ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim 0 z) (extw m 0)‖ * ‖W.unitary (Sum.elim w z) (extw m w)‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h5 : ∑ z : Fin m → Fin 2, ‖W.unitary (Sum.elim 0 z) (extw m 0)‖ * ‖W.unitary (Sum.elim w z) (extw m w)‖ ≤ 1 := by
    nlinarith
  linarith

end Bounds

end L6

namespace L6
open L9 L7

section Hyp
variable {n : Type} [Fintype n] [DecidableEq n]

theorem entry_le (Δ : Matrix n n ℂ) (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0) (x y : n) :
    ‖Δ x y‖ ≤ traceNorm Δ / 2 := by
  rw [traceNorm_herm Δ hΔ]
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hΔ.eigenvalues with hlam
  have hspec : Δ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : U * star U = 1 := by
    have := Unitary.coe_star_mul_self (hΔ.eigenvectorUnitary)
    exact mul_eq_one_comm.mp this
  have hsum0 : ∑ i, lam i = 0 := by
    have h1 := hΔ.trace_eq_sum_eigenvalues
    rw [htr] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, h1]
    rfl
  have hlam_le : ∀ i, |lam i| ≤ (∑ k, |lam k|) / 2 := by
    intro i
    have h1 : lam i = -(∑ k ∈ Finset.univ.erase i, lam k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum0; linarith
    have h2 : |lam i| ≤ ∑ k ∈ Finset.univ.erase i, |lam k| := by
      rw [h1, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ k, |lam k| = |lam i| + ∑ k ∈ Finset.univ.erase i, |lam k| :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    linarith
  have hentry : Δ x y = ∑ i, U x i * ((lam i : ℝ) : ℂ) * star (U y i) := by
    rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp only [if_neg hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow : ∀ z, ∑ i, ‖U z i‖ ^ 2 = 1 := by
    intro z
    have := congrFun (congrFun hUU z) z
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    simp only [Matrix.star_apply, Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.mul_conj']; norm_cast
  rw [hentry]
  calc ‖∑ i, U x i * ((lam i : ℝ) : ℂ) * star (U y i)‖
      ≤ ∑ i, ‖U x i‖ * |lam i| * ‖U y i‖ := by
        refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖U x i‖ * ((∑ k, |lam k|) / 2) * ‖U y i‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have := hlam_le i
        have h0 := norm_nonneg (U x i)
        have h1 := norm_nonneg (U y i)
        nlinarith [mul_nonneg h0 h1]
    _ = ((∑ k, |lam k|) / 2) * ∑ i, ‖U x i‖ * ‖U y i‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ((∑ k, |lam k|) / 2) * 1 := by
        have hS : 0 ≤ (∑ k, |lam k|) / 2 := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hS
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖U x i‖) (fun i => ‖U y i‖)
        rw [hrow x, hrow y, mul_one] at h2
        have h4 : 0 ≤ ∑ i, ‖U x i‖ * ‖U y i‖ := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        nlinarith
    _ = (∑ k, |lam k|) / 2 := mul_one _

end Hyp

end L6

namespace L6
open L9 L7

section Hyp2
variable {L : ℕ}

noncomputable def fU (a : Fin L → ℝ) (x : QX L → Fin 2) : ℂ :=
  Complex.exp (-(Complex.I * ((1 : ℝ) : ℂ)) * ∑ j, ((a j : ℝ) : ℂ) * (if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0))

theorem U2q_diag (a : Fin L → ℝ) : U2q a = Matrix.diagonal (fU a) := by
  unfold U2q H2q fU
  have : ∀ j : Fin L, proj11 j = Matrix.diagonal (fun x : QX L → Fin 2 =>
      if x (j, 0) = 1 ∧ x (j, 1) = 1 then (1 : ℂ) else 0) := fun j => rfl
  simp_rw [this, smul_diag]
  rw [sum_diag, evolve_diag]

theorem fU_zero (a : Fin L → ℝ) : fU a 0 = 1 := by
  unfold fU; simp

theorem fU_norm (a : Fin L → ℝ) (x : QX L → Fin 2) : ‖fU a x‖ = 1 := by
  unfold fU
  rw [Complex.norm_exp]
  have : (-(Complex.I * ((1 : ℝ) : ℂ)) * ∑ j, ((a j : ℝ) : ℂ) * (if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0)).re = 0 := by
    have hs : (∑ j, ((a j : ℝ) : ℂ) * (if x (j, 0) = 1 ∧ x (j, 1) = 1 then (1 : ℂ) else 0)) =
        ((∑ j, a j * (if x (j, 0) = 1 ∧ x (j, 1) = 1 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> simp
    rw [hs]; simp
  rw [this, Real.exp_zero]

variable {X : Type} [Fintype X] [DecidableEq X]

theorem withZeroAncilla_two (m : ℕ) (f g : (X → Fin 2) → ℂ) :
    withZeroAncilla m (Matrix.vecMulVec f (star g)) = Matrix.vecMulVec (extZ m f) (star (extZ m g)) := by
  ext x y
  unfold withZeroAncilla extZ
  simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases hx : ∀ i, x (Sum.inr i) = 0 <;> by_cases hy : ∀ i, y (Sum.inr i) = 0 <;> simp [hx, hy]

theorem dilation_two (m : ℕ) (W : Circuit (X ⊕ Fin m)) (f g : (X → Fin 2) → ℂ) :
    dilationChannel W (Matrix.vecMulVec f (star g)) =
      traceAncilla m (Matrix.vecMulVec (W.unitary *ᵥ extZ m f) (star (W.unitary *ᵥ extZ m g))) := by
  unfold dilationChannel
  rw [withZeroAncilla_two, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem dilation_add (m : ℕ) (W : Circuit (X ⊕ Fin m)) (A B : Op X) :
    dilationChannel W (A + B) = dilationChannel W A + dilationChannel W B := by
  unfold dilationChannel
  have h1 : withZeroAncilla m (A + B) = withZeroAncilla m A + withZeroAncilla m B := by
    ext x y; unfold withZeroAncilla; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [h1, Matrix.mul_add, Matrix.add_mul]
  ext x y; unfold traceAncilla; simp only [Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]

theorem dilation_smul (m : ℕ) (W : Circuit (X ⊕ Fin m)) (c : ℂ) (A : Op X) :
    dilationChannel W (c • A) = c • dilationChannel W A := by
  unfold dilationChannel
  have h1 : withZeroAncilla m (c • A) = c • withZeroAncilla m A := by
    ext x y; unfold withZeroAncilla; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  ext x y; unfold traceAncilla; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem dilation_sum (m : ℕ) (W : Circuit (X ⊕ Fin m)) {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → Op X) :
    dilationChannel W (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i • dilationChannel W (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := dilation_smul m W 0 0
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dilation_add, dilation_smul, ih]

theorem extZ_single (m : ℕ) (w : X → Fin 2) :
    extZ m (Pi.single w 1) = Pi.single (Sum.elim w 0 : X ⊕ Fin m → Fin 2) 1 := by
  funext u
  unfold extZ
  simp only [Pi.single_apply]
  have key : u = Sum.elim w 0 ↔ (∀ i, u (Sum.inr i) = 0) ∧ (fun q => u (Sum.inl q)) = w := by
    constructor
    · intro h; subst h; exact ⟨fun i => rfl, rfl⟩
    · rintro ⟨h1, h2⟩; funext q; cases q with
      | inl p => simp [← h2]
      | inr i => simp [h1 i]
  by_cases h1 : ∀ i, u (Sum.inr i) = 0
  · by_cases h2 : (fun q => u (Sum.inl q)) = w
    · rw [if_pos h1, if_pos h2, if_pos (key.mpr ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (key.mp h).2)]
  · rw [if_neg h1, if_neg (fun h => h1 (key.mp h).1)]

theorem dil_psd (m : ℕ) (W : Circuit (X ⊕ Fin m)) (f : (X → Fin 2) → ℂ) :
    (dilationChannel W (Matrix.vecMulVec f (star f))).PosSemidef := by
  rw [dilation_two]
  set v := W.unitary *ᵥ extZ m f
  have hsum : traceAncilla m (Matrix.vecMulVec v (star v)) =
      ∑ z, Matrix.vecMulVec (L7.col m v z) (star (L7.col m v z)) := by
    ext x y
    simp [traceAncilla, Matrix.sum_apply, Matrix.vecMulVec_apply, L7.col]
  rw [hsum]
  exact Matrix.posSemidef_sum _ (fun z _ => Matrix.posSemidef_vecMulVec_self_star _)

theorem dil_trace (m : ℕ) (W : Circuit (X ⊕ Fin m)) (f : (X → Fin 2) → ℂ) :
    (dilationChannel W (Matrix.vecMulVec f (star f))).trace = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [dilation_two]
  set v := W.unitary *ᵥ extZ m f with hvdef
  have hv1 : ∑ w, ‖v w‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
    rw [hvdef, normsq_unitary _ (circuit_unitary W), extZ_normsq]
  have hsplit : ∑ w, ‖v w‖ ^ 2 = ∑ z, ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X (Fin m) (Fin 2)).symm
      (fun p : (X → Fin 2) × (Fin m → Fin 2) => ‖v (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold Matrix.trace traceAncilla
  simp only [Matrix.diag, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [← hv1, hsplit, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [Complex.star_def, Complex.mul_conj']

end Hyp2

end L6

namespace L6
open L9 L7

section Hyp3
variable {L : ℕ}

theorem gW_entry (m : ℕ) (W : Circuit (QX L ⊕ Fin m)) (w : QX L → Fin 2) :
    (dilationChannel W (Matrix.vecMulVec (Pi.single w 1) (star (Pi.single (0 : QX L → Fin 2) 1)))) w 0 = gW m W w := by
  rw [dilation_two, extZ_single, extZ_single]
  unfold traceAncilla gW
  simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  unfold extw
  simp only [Matrix.transpose_apply, Matrix.col_apply]
  ring

theorem offdiag_scalar (ux vx uy vy r : ℂ) (hr : r * star r = 1 / 2) :
    ∑ c : Fin 4, ((1 / 2 : ℂ) * star (Complex.I ^ (c : ℕ))) * ((r * (vx + Complex.I ^ (c : ℕ) * ux)) *
      star (r * (vy + Complex.I ^ (c : ℕ) * uy))) = ux * star vy := by
  rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  simp only [Fin.val_zero, Fin.val_one, h2, h3, pow_zero, pow_one, star_mul', star_add, star_one]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hsI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [hI2, hI3]
  simp only [star_neg, star_one, hsI]
  ring_nf
  rw [Complex.I_sq]
  ring_nf
  linear_combination (2 * ux * star vy) * hr

end Hyp3

end L6

namespace L6
open L9 L7

section Hyp4
variable {L : ℕ}

theorem conjBy_sum (U : Op (QX L)) (κ : Fin 4 → ℂ) (ρ : Fin 4 → Op (QX L)) :
    conjBy U (∑ c, κ c • ρ c) = ∑ c, κ c • conjBy U (ρ c) := by
  unfold conjBy
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem U2q_mulVec (a : Fin L → ℝ) (ψ : (QX L → Fin 2) → ℂ) : U2q a *ᵥ ψ = fun x => fU a x * ψ x := by
  rw [U2q_diag]; funext x; rw [Matrix.mulVec_diagonal]

theorem normsq_U2q (a : Fin L → ℝ) (ψ : (QX L → Fin 2) → ℂ) :
    ∑ x, ‖(U2q a *ᵥ ψ) x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [U2q_mulVec]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [norm_mul, fU_norm, one_mul]

theorem trace_vmv (f : (QX L → Fin 2) → ℂ) :
    (Matrix.vecMulVec f (star f)).trace = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.star_def, Complex.mul_conj']

theorem delta_entry (a : Fin L → ℝ) (ϵ : ℝ) (E : Op (QX L) → Op (QX L)) (k : ℕ) (p : Fin k → ℝ)
    (m : Fin k → ℕ) (W : (r : Fin k) → Circuit (QX L ⊕ Fin (m r))) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1)
    (hEq : ∀ ρ, E ρ = ∑ r, ((p r : ℝ) : ℂ) • dilationChannel (W r) ρ)
    (happ : ∀ ρ : Op (QX L), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ)
    (ψ : (QX L → Fin 2) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (x y : QX L → Fin 2) :
    ‖(conjBy (U2q a) (Matrix.vecMulVec ψ (star ψ)) - E (Matrix.vecMulVec ψ (star ψ))) x y‖ ≤ ϵ := by
  set ρ := Matrix.vecMulVec ψ (star ψ) with hρ
  have hρd : IsDensity ρ := ⟨Matrix.posSemidef_vecMulVec_self_star _, by rw [hρ, trace_vmv, hψ]; simp⟩
  have hc : conjBy (U2q a) ρ = Matrix.vecMulVec (U2q a *ᵥ ψ) (star (U2q a *ᵥ ψ)) := by
    unfold conjBy; rw [hρ, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  have hH1 : (conjBy (U2q a) ρ).IsHermitian := by rw [hc]; exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hpsd : ∀ r, (((p r : ℝ) : ℂ) • dilationChannel (W r) ρ).PosSemidef := by
    intro r
    have hp : (0 : ℂ) ≤ ((p r : ℝ) : ℂ) := by exact_mod_cast hp0 r
    exact (dil_psd (m r) (W r) ψ).smul hp
  have hH2 : (E ρ).IsHermitian := by rw [hEq]; exact (Matrix.posSemidef_sum _ (fun r _ => hpsd r)).isHermitian
  have ht1 : (conjBy (U2q a) ρ).trace = 1 := by rw [hc, trace_vmv, normsq_U2q, hψ]; simp
  have ht2 : (E ρ).trace = 1 := by
    rw [hEq, Matrix.trace_sum]
    have : ∀ r, (((p r : ℝ) : ℂ) • dilationChannel (W r) ρ).trace = ((p r : ℝ) : ℂ) := by
      intro r; rw [Matrix.trace_smul, hρ, dil_trace, hψ, smul_eq_mul]; simp
    simp_rw [this]
    rw [← Complex.ofReal_sum, hp1]; simp
  have hD := entry_le (conjBy (U2q a) ρ - E ρ) (hH1.sub hH2) (by rw [Matrix.trace_sub, ht1, ht2, sub_self]) x y
  have h := happ ρ hρd
  unfold traceDist at h
  linarith

theorem fg_bound (a : Fin L → ℝ) (ϵ : ℝ) (E : Op (QX L) → Op (QX L)) (k : ℕ) (p : Fin k → ℝ)
    (m : Fin k → ℕ) (W : (r : Fin k) → Circuit (QX L ⊕ Fin (m r))) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1)
    (hEq : ∀ ρ, E ρ = ∑ r, ((p r : ℝ) : ℂ) • dilationChannel (W r) ρ)
    (happ : ∀ ρ : Op (QX L), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ)
    (w : QX L → Fin 2) (hw : w ≠ 0) :
    ‖fU a w - ∑ r, ((p r : ℝ) : ℂ) * gW (m r) (W r) w‖ ≤ 2 * ϵ := by
  set u : (QX L → Fin 2) → ℂ := Pi.single w 1 with hu
  set v : (QX L → Fin 2) → ℂ := Pi.single 0 1 with hv
  set r0 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hr0
  have hr : r0 * star r0 = 1 / 2 := sqrt2_inv_sq
  set ψ : Fin 4 → (QX L → Fin 2) → ℂ := fun c => r0 • (v + Complex.I ^ (c : ℕ) • u) with hψ
  set κ : Fin 4 → ℂ := fun c => (1 / 2 : ℂ) * star (Complex.I ^ (c : ℕ)) with hκ
  have hdec : Matrix.vecMulVec u (star v) = ∑ c, κ c • Matrix.vecMulVec (ψ c) (star (ψ c)) := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hψ, hκ, Pi.smul_apply,
      Pi.add_apply]
    exact (offdiag_scalar (u x) (v x) (u y) (v y) r0 hr).symm
  have hunit : ∀ c, ∑ x, ‖ψ c x‖ ^ 2 = 1 := by
    intro c
    have h := L8.two_point_unit (0 : QX L → Fin 2) w (Ne.symm hw) r0 (Complex.I ^ (c : ℕ))
    have hI : star (Complex.I ^ (c : ℕ)) * Complex.I ^ (c : ℕ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul']; simp
    rw [hI, mul_comm (star r0) r0, hr] at h
    have h2 := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h2
    have e : ∀ x, (star (ψ c x) * ψ c x).re = ‖ψ c x‖ ^ 2 := by
      intro x; rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have e2 : ∑ x, ‖ψ c x‖ ^ 2 = ∑ x, (star ((r0 • (Pi.single 0 1 + Complex.I ^ (c : ℕ) • Pi.single w 1) :
        (QX L → Fin 2) → ℂ) x) * (r0 • (Pi.single 0 1 + Complex.I ^ (c : ℕ) • Pi.single w 1) : (QX L → Fin 2) → ℂ) x).re := by
      refine Finset.sum_congr rfl (fun x _ => ?_); rw [← e x]
    rw [e2, h2]; norm_num
  have hΔ := fun c => delta_entry a ϵ E k p m W hp0 hp1 hEq happ (ψ c) (hunit c) w 0
  have hlin : conjBy (U2q a) (Matrix.vecMulVec u (star v)) - E (Matrix.vecMulVec u (star v)) =
      ∑ c, κ c • (conjBy (U2q a) (Matrix.vecMulVec (ψ c) (star (ψ c))) - E (Matrix.vecMulVec (ψ c) (star (ψ c)))) := by
    rw [hdec, conjBy_sum]
    simp_rw [hEq, dilation_sum, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
    rw [smul_comm]
  have hL : (conjBy (U2q a) (Matrix.vecMulVec u (star v))) w 0 = fU a w := by
    unfold conjBy
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, U2q_mulVec, U2q_mulVec]
    simp [hu, hv, Matrix.vecMulVec_apply, fU_zero]
  have hR : (E (Matrix.vecMulVec u (star v))) w 0 = ∑ r, ((p r : ℝ) : ℂ) * gW (m r) (W r) w := by
    rw [hEq, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, hu, hv, gW_entry]
  have hentry := congrFun (congrFun hlin w) 0
  rw [Matrix.sub_apply, hL, hR, Matrix.sum_apply] at hentry
  rw [hentry]
  refine le_trans (norm_sum_le _ _) ?_
  have hk : ∀ c, ‖κ c‖ = 1 / 2 := by
    intro c; simp [hκ, norm_mul, norm_pow]
  calc ∑ c, ‖(κ c • (conjBy (U2q a) (Matrix.vecMulVec (ψ c) (star (ψ c))) - E (Matrix.vecMulVec (ψ c) (star (ψ c))))) w 0‖
      ≤ ∑ c : Fin 4, (1 / 2 : ℝ) * ϵ := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hk]
        exact mul_le_mul_of_nonneg_left (hΔ c) (by norm_num)
    _ = 2 * ϵ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

end Hyp4

end L6

namespace L6
open L9 L7

section Hyp5
variable {L : ℕ}

theorem fg_all (a : Fin L → ℝ) (ϵ : ℝ) (E : Op (QX L) → Op (QX L)) (k : ℕ) (p : Fin k → ℝ)
    (m : Fin k → ℕ) (W : (r : Fin k) → Circuit (QX L ⊕ Fin (m r))) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1)
    (hEq : ∀ ρ, E ρ = ∑ r, ((p r : ℝ) : ℂ) • dilationChannel (W r) ρ)
    (happ : ∀ ρ : Op (QX L), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ)
    (w : QX L → Fin 2) :
    ‖fU a w - ∑ r, ((p r : ℝ) : ℂ) * gW (m r) (W r) w‖ ≤ 2 * ϵ := by
  by_cases hw : w = 0
  · subst hw
    have h1 : ∑ x, ‖((Pi.single (0 : QX L → Fin 2) (1 : ℂ) : (QX L → Fin 2) → ℂ)) x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : QX L → Fin 2)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd := delta_entry a ϵ E k p m W hp0 hp1 hEq happ _ h1 0 0
    have hL : (conjBy (U2q a) (Matrix.vecMulVec (Pi.single (0 : QX L → Fin 2) (1 : ℂ))
        (star (Pi.single (0 : QX L → Fin 2) (1 : ℂ))))) 0 0 = fU a 0 := by
      unfold conjBy
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, U2q_mulVec]
      simp [Matrix.vecMulVec_apply, fU_zero]
    have hR : (E (Matrix.vecMulVec (Pi.single (0 : QX L → Fin 2) (1 : ℂ))
        (star (Pi.single (0 : QX L → Fin 2) (1 : ℂ))))) 0 0 =
        ∑ r, ((p r : ℝ) : ℂ) * gW (m r) (W r) 0 := by
      rw [hEq, Matrix.sum_apply]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul, gW_entry]
    rw [Matrix.sub_apply, hL, hR] at hd
    have hϵ0 : 0 ≤ ϵ := le_trans (norm_nonneg _) hd
    linarith
  · exact fg_bound a ϵ E k p m W hp0 hp1 hEq happ w hw

theorem sq_bound {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1) (f : ℂ) (hf : ‖f‖ = 1)
    (g : Fin k → ℂ) (hg : ∀ r, ‖g r‖ ≤ 1) (δ : ℝ) (hδ : ‖f - ∑ r, ((p r : ℝ) : ℂ) * g r‖ ≤ δ) :
    ∑ r, p r * ‖g r - f‖ ^ 2 ≤ 2 * δ := by
  have e1 : ∀ r, ‖g r - f‖ ^ 2 ≤ 2 - 2 * (g r * (starRingEnd ℂ) f).re := by
    intro r
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hf]
    have := hg r
    have h0 := norm_nonneg (g r)
    nlinarith
  have e2 : ∑ r, p r * ‖g r - f‖ ^ 2 ≤ ∑ r, p r * (2 - 2 * (g r * (starRingEnd ℂ) f).re) :=
    Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (e1 r) (hp0 r))
  have e3 : ∑ r, p r * (2 - 2 * (g r * (starRingEnd ℂ) f).re) =
      2 * ((f - ∑ r, ((p r : ℝ) : ℂ) * g r) * (starRingEnd ℂ) f).re := by
    have hff : (f * (starRingEnd ℂ) f).re = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]; simp
    rw [sub_mul, Complex.sub_re, hff, Finset.sum_mul, Complex.re_sum]
    have : ∀ r, (((p r : ℝ) : ℂ) * g r * (starRingEnd ℂ) f).re = p r * (g r * (starRingEnd ℂ) f).re := by
      intro r; rw [mul_assoc, Complex.re_ofReal_mul]
    simp_rw [this]
    have h2 : ∑ r, p r * (2 - 2 * (g r * (starRingEnd ℂ) f).re) =
        2 * ∑ r, p r - 2 * ∑ r, p r * (g r * (starRingEnd ℂ) f).re := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [h2, hp1]; ring
  have e4 : ((f - ∑ r, ((p r : ℝ) : ℂ) * g r) * (starRingEnd ℂ) f).re ≤ δ := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, Complex.norm_conj, hf, mul_one]; exact hδ
  linarith

end Hyp5

end L6

namespace L6
open L9 L7

section PerS
variable {L : ℕ}

theorem tau_card (m : ℕ) (W : Circuit (QX L ⊕ Fin m)) :
    (tau (Finset.univ.filter (fun p : QX L => (Sum.inl p : QX L ⊕ Fin m) ∉ touched W))).card ≤ (touched W).card := by
  apply Finset.card_le_card_of_injOn (fun j => if (Sum.inl (j, 0) : QX L ⊕ Fin m) ∈ touched W then
    (Sum.inl (j, 0) : QX L ⊕ Fin m) else Sum.inl (j, 1))
  · intro j hj
    simp only [tau, Finset.coe_filter, Finset.mem_univ, true_and,  Finset.mem_filter,
      not_not] at hj
    simp only [Finset.mem_coe]
    split_ifs with h
    · exact h
    · rcases hj with h' | h'
      · exact absurd h' h
      · exact h'
  · intro j _ j' _ hjj
    simp only at hjj
    split_ifs at hjj <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at hjj <;> exact hjj.1

theorem circuit_F (m : ℕ) (W : Circuit (QX L ⊕ Fin m)) :
    ∃ (τ : Finset (Fin L)) (F : Finset (Fin L) → ℂ), τ.card ≤ (touched W).card ∧ (∀ A, ‖F A‖ ≤ 2) ∧
      ∀ S : Finset (Fin L), ∀ c : ℂ, ‖c‖ = 1 → ‖F (S ∩ τ) - c‖ ≤
        6 * (‖gW m W (zz 1 1 S) * gW m W (zz 0 0 S) - c‖ + ‖gW m W (zz 1 0 S) * gW m W (zz 0 1 S) - 1‖) := by
  set UX := Finset.univ.filter (fun p : QX L => (Sum.inl p : QX L ⊕ Fin m) ∉ touched W) with hUX
  have hgood : ∀ g ∈ W, ∀ q ∈ Uin m UX, q ∉ g.support ∨ g.support = {q} := by
    intro g hg q hq
    unfold Uin at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    have hp' : (Sum.inl p : QX L ⊕ Fin m) ∉ touched W := (Finset.mem_filter.mp hp).2
    exact untouched_good W _ hp' g hg
  obtain ⟨V, R, hR, hWR⟩ := circuit_fact (Uin m UX) W hgood
  set τ := tau UX with hτ
  set n : Finset (Fin L) → ℂ := fun A => Hh m UX R (zz 1 1 A) * Hh m UX R (zz 0 0 A) with hn
  set d : Finset (Fin L) → ℂ := fun A => Hh m UX R (zz 1 0 A) * Hh m UX R (zz 0 1 A) with hd
  refine ⟨τ, fun A => cap (n A / d A), tau_card m W, fun A => cap_norm _, ?_⟩
  intro S c hc
  set Φ₀ := ∏ q ∈ Uin m UX, star (V q 0 0)
  set Φ : (QX L → Fin 2) → ℂ := fun w => ∏ q ∈ Uin m UX, V q (extw m w q) (extw m w q)
  have hg : ∀ w, gW m W w = Φ₀ * Φ w * Hh m UX R w := fun w => gW_fact m W UX V R hR hWR w
  have hoff : ∀ a b : Fin 2, Hh m UX R (zz a b S) = Hh m UX R (zz a b (S ∩ τ)) := fun a b =>
    Hh_off m UX R hR _ _ (zz_off UX a b S)
  have hcross := Phi_cross m UX V S
  apply F_bound (gW m W (zz 1 1 S) * gW m W (zz 0 0 S)) (gW m W (zz 1 0 S) * gW m W (zz 0 1 S))
    (Φ₀ * Φ₀ * (Φ (zz 1 0 S) * Φ (zz 0 1 S))) (n (S ∩ τ)) (d (S ∩ τ)) c _ _ hc
  · rw [hg, hg, hn]; simp only; rw [← hoff, ← hoff]
    have : Φ (zz 1 1 S) * Φ (zz 0 0 S) = Φ (zz 1 0 S) * Φ (zz 0 1 S) := hcross
    linear_combination (Φ₀ * Φ₀ * Hh m UX R (zz 1 1 S) * Hh m UX R (zz 0 0 S)) * this
  · rw [hg, hg, hd]; simp only; rw [← hoff, ← hoff]; ring

theorem fU_zz_ne (a : Fin L → ℝ) (S : Finset (Fin L)) (x y : Fin 2) (hxy : x = 0 ∨ y = 0) :
    fU a (zz x y S) = 1 := by
  unfold fU
  have hs : ∑ j, ((a j : ℝ) : ℂ) * (if zz x y S (j, 0) = 1 ∧ zz x y S (j, 1) = 1 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have : ¬ (zz x y S (j, 0) = 1 ∧ zz x y S (j, 1) = 1) := by
      unfold zz
      by_cases hj : j ∈ S
      · simp only [hj, if_true]
        rcases hxy with h | h <;> simp [h]
      · simp [hj]
    rw [if_neg this, mul_zero]
  rw [hs]; simp

theorem fU_zz_norm (a : Fin L → ℝ) (S : Finset (Fin L)) : ‖fU a (zz 1 1 S)‖ = 1 := fU_norm a _

end PerS

end L6

namespace L6
open L9 L7

section Prob
variable {L : ℕ}

noncomputable def Pnu (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (s : Fin L → ℤˣ) : ℝ :=
  ∏ j, biasedSignProb a ϵ K ν j (s j)

def Ssub (K : ℕ) (s : Fin L → ℤˣ) : Finset (Fin L) := Finset.univ.filter (fun j => K ≤ j.val ∧ s j = 1)

def sgnA (A : Finset (Fin L)) (j : Fin L) : ℤˣ := if j ∈ A then 1 else -1

noncomputable def margW (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (B A : Finset (Fin L)) : ℝ :=
  ∏ j ∈ B, biasedSignProb a ϵ K ν j (sgnA A j)

theorem Pnu_sum (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) : ∑ s, Pnu a ϵ K ν s = 1 := by
  unfold Pnu
  rw [← Fintype.prod_sum (fun j σ => biasedSignProb a ϵ K ν j σ)]
  exact Finset.prod_eq_one (fun j _ => sum_biased a ϵ K ν j)

theorem Pnu_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (s : Fin L → ℤˣ) :
    0 ≤ Pnu a ϵ K ν s :=
  Finset.prod_nonneg (fun j _ => biased_nonneg a ha ϵ K ν j (s j))

theorem fiber_weight (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (B : Finset (Fin L)) (hB : ∀ j ∈ B, K ≤ j.val)
    (A : Finset (Fin L)) (hA : A ⊆ B) :
    ∑ s, (if Ssub K s ∩ B = A then Pnu a ϵ K ν s else 0) = margW a ϵ K ν B A := by
  have hiff : ∀ s : Fin L → ℤˣ, Ssub K s ∩ B = A ↔ ∀ j ∈ B, s j = sgnA A j := by
    intro s
    constructor
    · intro h j hj
      unfold sgnA
      by_cases hjA : j ∈ A
      · rw [if_pos hjA]
        rw [← h] at hjA
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hjA).1).2.2
      · rw [if_neg hjA]
        rcases Int.units_eq_one_or (s j) with h1 | h1
        · exfalso; apply hjA; rw [← h]
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB j hj, h1⟩, hj⟩
        · exact h1
    · intro h
      ext j
      simp only [Finset.mem_inter, Ssub, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hs⟩, hj⟩
        have := h j hj
        unfold sgnA at this
        by_contra hjA
        rw [if_neg hjA] at this
        rw [this] at hs
        exact absurd hs (by decide)
      · intro hjA
        have hj := hA hjA
        refine ⟨⟨hB j hj, ?_⟩, hj⟩
        have := h j hj
        unfold sgnA at this
        rw [if_pos hjA] at this
        exact this
  have hprod : ∀ s : Fin L → ℤˣ, (if Ssub K s ∩ B = A then Pnu a ϵ K ν s else 0) =
      ∏ j, (biasedSignProb a ϵ K ν j (s j) * (if j ∈ B then (if s j = sgnA A j then 1 else 0) else 1)) := by
    intro s
    rw [Finset.prod_mul_distrib]
    unfold Pnu
    have hind : ∏ j, (if j ∈ B then (if s j = sgnA A j then (1 : ℝ) else 0) else 1) =
        if (∀ j ∈ B, s j = sgnA A j) then 1 else 0 := by
      by_cases h : ∀ j ∈ B, s j = sgnA A j
      · rw [if_pos h]
        refine Finset.prod_eq_one (fun j _ => ?_)
        by_cases hj : j ∈ B
        · rw [if_pos hj, if_pos (h j hj)]
        · rw [if_neg hj]
      · rw [if_neg h]
        push Not at h
        obtain ⟨j, hj, hne⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_pos hj, if_neg hne])
    rw [hind]
    by_cases h : ∀ j ∈ B, s j = sgnA A j
    · rw [if_pos ((hiff s).mpr h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((hiff s).mp h')), if_neg h, mul_zero]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j σ => biasedSignProb a ϵ K ν j σ * (if j ∈ B then (if σ = sgnA A j then 1 else 0) else 1))]
  unfold margW
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ B)]
  have h1 : ∏ j ∈ Finset.univ.filter (fun j => j ∈ B), ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ *
      (if j ∈ B then (if σ = sgnA A j then 1 else 0) else 1) = ∏ j ∈ B, biasedSignProb a ϵ K ν j (sgnA A j) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp only [hj, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have h2 : ∏ j ∈ Finset.univ.filter (fun j => j ∉ B), ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ *
      (if j ∈ B then (if σ = sgnA A j then 1 else 0) else 1) = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hjB : j ∉ B := (Finset.mem_filter.mp hj).2
    simp only [hjB, if_false, mul_one]
    exact sum_biased a ϵ K ν j
  rw [h1, h2, mul_one]

theorem marginal (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (B : Finset (Fin L)) (hB : ∀ j ∈ B, K ≤ j.val)
    (φ : Finset (Fin L) → ℝ) :
    ∑ s, Pnu a ϵ K ν s * φ (Ssub K s ∩ B) = ∑ A ∈ B.powerset, margW a ϵ K ν B A * φ A := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := B.powerset) (g := fun s => Ssub K s ∩ B)
    (fun s _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  have hA' : A ⊆ B := Finset.mem_powerset.mp hA
  rw [← fiber_weight a ϵ K ν B hB A hA', Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with h
  · rw [h]
  · simp

end Prob

end L6

namespace L6
open L9 L7

section Prob2
variable {L : ℕ}

theorem margW_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (B A : Finset (Fin L)) :
    0 ≤ margW a ϵ K ν B A :=
  Finset.prod_nonneg (fun j _ => biased_nonneg a ha ϵ K ν j _)

theorem biased_tail (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (j : Fin L) (hj : K ≤ j.val) :
    biasedSignProb a ϵ K 1 j 1 = (1 + signBias a ϵ K) / 2 ∧ biasedSignProb a ϵ K 1 j (-1) = (1 - signBias a ϵ K) / 2 ∧
    biasedSignProb a ϵ K (-1) j 1 = (1 - signBias a ϵ K) / 2 ∧
      biasedSignProb a ϵ K (-1) j (-1) = (1 + signBias a ϵ K) / 2 := by
  have hjK : ¬ j.val < K := by omega
  unfold biasedSignProb
  simp only [if_neg hjK]
  refine ⟨by simp, by simp; ring, by simp; ring, by simp⟩

theorem hf_sum (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ)
    (hη0 : 0 ≤ signBias a ϵ K) (hη1 : signBias a ϵ K ≤ 1) :
    ∀ B : Finset (Fin L), (∀ j ∈ B, K ≤ j.val) →
      (1 - signBias a ϵ K ^ 2) ^ B.card * (1 / 2) ≤
        ∑ A ∈ B.powerset, L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) := by
  set η := signBias a ϵ K with hηdef
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    simp [margW, L8.hf]
    norm_num
  | insert j B hj ih =>
    intro hB
    have hjK : K ≤ j.val := hB j (Finset.mem_insert_self j B)
    have ih' := ih (fun i hi => hB i (Finset.mem_insert_of_mem hi))
    obtain ⟨b1, b2, b3, b4⟩ := biased_tail a ϵ K j hjK
    rw [Finset.sum_powerset_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hA : ∀ ν : ℤˣ, ∀ A ∈ B.powerset, margW a ϵ K ν (insert j B) A =
        biasedSignProb a ϵ K ν j (-1) * margW a ϵ K ν B A := by
      intro ν A hA
      have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.mp hA h)
      unfold margW
      rw [Finset.prod_insert hj]
      unfold sgnA; rw [if_neg hjA]
    have hA2 : ∀ ν : ℤˣ, ∀ A ∈ B.powerset, margW a ϵ K ν (insert j B) (insert j A) =
        biasedSignProb a ϵ K ν j 1 * margW a ϵ K ν B A := by
      intro ν A hA
      unfold margW
      rw [Finset.prod_insert hj]
      congr 1
      · unfold sgnA; rw [if_pos (Finset.mem_insert_self j A)]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        unfold sgnA
        simp [Finset.mem_insert, hij]
    simp only [← hηdef] at b1 b2 b3 b4
    have hterm : ∀ A ∈ B.powerset,
        L8.hf (margW a ϵ K 1 (insert j B) A) (margW a ϵ K (-1) (insert j B) A) +
        L8.hf (margW a ϵ K 1 (insert j B) (insert j A)) (margW a ϵ K (-1) (insert j B) (insert j A)) =
        L8.hf ((1 - η) / 2 * margW a ϵ K 1 B A) ((1 + η) / 2 * margW a ϵ K (-1) B A) +
        L8.hf ((1 + η) / 2 * margW a ϵ K 1 B A) ((1 - η) / 2 * margW a ϵ K (-1) B A) := by
      intro A hA'
      rw [hA 1 A hA', hA (-1) A hA', hA2 1 A hA', hA2 (-1) A hA', b1, b2, b3, b4]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm]
    have hq0 : 0 ≤ 1 - η ^ 2 := by nlinarith
    calc (1 - η ^ 2) ^ B.card * (1 - η ^ 2) * (1 / 2)
        = (1 - η ^ 2) * ((1 - η ^ 2) ^ B.card * (1 / 2)) := by ring
      _ ≤ (1 - η ^ 2) * ∑ A ∈ B.powerset, L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ = ∑ A ∈ B.powerset, (1 - η ^ 2) * L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun A _ => ?_)
          have h := L8.hf_split (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) η (margW_nonneg a ha ϵ K 1 B A)
            (margW_nonneg a ha ϵ K (-1) B A) hη0 hη1
          have e1 : (1 - η) / 2 * margW a ϵ K 1 B A = margW a ϵ K 1 B A * ((1 - η) / 2) := by ring
          have e2 : (1 + η) / 2 * margW a ϵ K (-1) B A = margW a ϵ K (-1) B A * ((1 + η) / 2) := by ring
          have e3 : (1 + η) / 2 * margW a ϵ K 1 B A = margW a ϵ K 1 B A * ((1 + η) / 2) := by ring
          have e4 : (1 - η) / 2 * margW a ϵ K (-1) B A = margW a ϵ K (-1) B A * ((1 - η) / 2) := by ring
          rw [e1, e2, e3, e4]
          linarith

end Prob2

end L6

namespace L6
open L9 L7

section Conc
variable {L : ℕ}

theorem prod_two (j k : Fin L) (hjk : j ≠ k) (u w : Fin L → ℝ) :
    ∏ i, (if i = j then u i else if i = k then w i else 1) = u j * w k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl]
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hk, if_neg (Ne.symm hjk), if_pos rfl]
  rw [Finset.prod_eq_one (fun i hi => by
    have h1 : i ≠ k := Finset.ne_of_mem_erase hi
    have h2 : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    rw [if_neg h2, if_neg h1]), mul_one]

theorem E2 (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (j k : Fin L) (hjk : j ≠ k) (f g : ℤˣ → ℝ) :
    ∑ s, Pnu a ϵ K ν s * (f (s j) * g (s k)) =
      (∑ σ, biasedSignProb a ϵ K ν j σ * f σ) * (∑ σ, biasedSignProb a ϵ K ν k σ * g σ) := by
  have h1 : ∀ s : Fin L → ℤˣ, Pnu a ϵ K ν s * (f (s j) * g (s k)) =
      ∏ i, (biasedSignProb a ϵ K ν i (s i) * (if i = j then f (s i) else if i = k then g (s i) else 1)) := by
    intro s
    rw [Finset.prod_mul_distrib, prod_two j k hjk (fun i => f (s i)) (fun i => g (s i))]
    rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i σ => biasedSignProb a ϵ K ν i σ * (if i = j then f σ else if i = k then g σ else 1))]
  have h2 : ∀ i, ∑ σ : ℤˣ, biasedSignProb a ϵ K ν i σ * (if i = j then f σ else if i = k then g σ else 1) =
      (if i = j then ∑ σ, biasedSignProb a ϵ K ν j σ * f σ else
        if i = k then ∑ σ, biasedSignProb a ϵ K ν k σ * g σ else 1) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hik : i = k
      · subst hik; simp [hij]
      · simp only [hij, hik, if_false, mul_one]; exact sum_biased a ϵ K ν i
  simp_rw [h2]
  exact prod_two j k hjk (fun _ => ∑ σ, biasedSignProb a ϵ K ν j σ * f σ) (fun _ => ∑ σ, biasedSignProb a ϵ K ν k σ * g σ)

theorem E1 (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (j : Fin L) (f : ℤˣ → ℝ) :
    ∑ s, Pnu a ϵ K ν s * f (s j) = ∑ σ, biasedSignProb a ϵ K ν j σ * f σ := by
  have h1 : ∀ s : Fin L → ℤˣ, Pnu a ϵ K ν s * f (s j) =
      ∏ i, (biasedSignProb a ϵ K ν i (s i) * (if i = j then f (s i) else 1)) := by
    intro s
    rw [Finset.prod_mul_distrib]
    unfold Pnu
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ j (fun i => f (s i))]
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i σ => biasedSignProb a ϵ K ν i σ * (if i = j then f σ else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [Finset.prod_eq_one (fun i hi => by
    simp only [if_neg (Finset.ne_of_mem_erase hi), mul_one]; exact sum_biased a ϵ K ν i), mul_one]
  simp

noncomputable def pnu (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) : ℝ := (1 + ((ν : ℤ) : ℝ) * signBias a ϵ K) / 2

noncomputable def ycen (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (j : Fin L) (σ : ℤˣ) : ℝ :=
  if K ≤ j.val then a j * ((if σ = 1 then 1 else 0) - pnu a ϵ K ν) else 0

theorem ycen_mean (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (hν : ν = 1 ∨ ν = -1) (j : Fin L) :
    ∑ σ, biasedSignProb a ϵ K ν j σ * ycen a ϵ K ν j σ = 0 := by
  rw [sum_units]
  unfold ycen
  by_cases hj : K ≤ j.val
  · obtain ⟨b1, b2, b3, b4⟩ := biased_tail a ϵ K j hj
    simp only [if_pos hj]
    unfold pnu
    rcases hν with h | h <;> subst h <;> simp [b1, b2, b3, b4] <;> ring
  · simp [hj]

theorem ycen_sq (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (hν : ν = 1 ∨ ν = -1) (j : Fin L) :
    ∑ σ, biasedSignProb a ϵ K ν j σ * (ycen a ϵ K ν j σ * ycen a ϵ K ν j σ) ≤
      (if K ≤ j.val then a j ^ 2 else 0) / 4 := by
  rw [sum_units]
  unfold ycen
  by_cases hj : K ≤ j.val
  · obtain ⟨b1, b2, b3, b4⟩ := biased_tail a ϵ K j hj
    simp only [if_pos hj]
    unfold pnu
    have hsq : ∀ t : ℝ, (1 + t) / 2 * ((1 - (1 + t) / 2) ^ 2) + (1 - t) / 2 * ((1 + t) / 2) ^ 2 ≤ 1 / 4 := by
      intro t; nlinarith [sq_nonneg t]
    rcases hν with h | h <;> subst h <;> simp [b1, b2, b3, b4] <;> nlinarith [sq_nonneg (signBias a ϵ K), sq_nonneg (a j),
      mul_nonneg (sq_nonneg (a j)) (sq_nonneg (signBias a ϵ K))]
  · simp [hj]

end Conc

end L6

namespace L6
open L9 L7

section Conc2
variable {L : ℕ}

theorem var_bound (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (hν : ν = 1 ∨ ν = -1) :
    ∑ s, Pnu a ϵ K ν s * (∑ j, ycen a ϵ K ν j (s j)) ^ 2 ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val), a j ^ 2) / 4 := by
  have h1 : ∀ s : Fin L → ℤˣ, Pnu a ϵ K ν s * (∑ j, ycen a ϵ K ν j (s j)) ^ 2 =
      ∑ j, ∑ k, Pnu a ϵ K ν s * (ycen a ϵ K ν j (s j) * ycen a ϵ K ν k (s k)) := by
    intro s
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j, ∑ s, ∑ k, Pnu a ϵ K ν s * (ycen a ϵ K ν j (s j) * ycen a ϵ K ν k (s k)) ≤
      (if K ≤ j.val then a j ^ 2 else 0) / 4 := by
    intro j
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hoff : ∑ k ∈ Finset.univ.erase j, ∑ s, Pnu a ϵ K ν s * (ycen a ϵ K ν j (s j) * ycen a ϵ K ν k (s k)) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      rw [E2 a ϵ K ν j k (Ne.symm (Finset.ne_of_mem_erase hk)), ycen_mean a ϵ K ν hν j, zero_mul]
    rw [hoff, add_zero]
    have := E1 a ϵ K ν j (fun σ => ycen a ϵ K ν j σ * ycen a ϵ K ν j σ)
    rw [this]
    exact ycen_sq a ϵ K ν hν j
  calc ∑ j, ∑ s, ∑ k, Pnu a ϵ K ν s * (ycen a ϵ K ν j (s j) * ycen a ϵ K ν k (s k))
      ≤ ∑ j, (if K ≤ j.val then a j ^ 2 else 0) / 4 := Finset.sum_le_sum (fun j _ => h2 j)
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val), a j ^ 2) / 4 := by
      rw [← Finset.sum_div, Finset.sum_filter]

theorem theta_eq (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (s : Fin L → ℤˣ) :
    (∑ j ∈ Ssub K s, a j) - pnu a ϵ K ν * tailMass a K = ∑ j, ycen a ϵ K ν j (s j) := by
  unfold ycen Ssub tailMass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : K ≤ j.val
  · by_cases hs : s j = 1
    · simp [hj, hs]; try ring
    · simp [hj, hs]; try ring
  · simp [hj]

theorem exp_diff (x y : ℝ) :
    ‖Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (-(Complex.I * (y : ℂ)))‖ ≤ |x - y| := by
  have e : Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (-(Complex.I * (y : ℂ))) =
      Complex.exp (-(Complex.I * (y : ℂ))) * (Complex.exp (-(Complex.I * ((x - y : ℝ) : ℂ))) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul]
  have h1 : ‖Complex.exp (-(Complex.I * (y : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, one_mul]
  set t := x - y
  have h2 : ‖Complex.exp (-(Complex.I * (t : ℂ))) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
    have : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [Real.cos_neg, Real.sin_neg]
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  have h3 : 2 - 2 * Real.cos t ≤ t ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith
  have h4 : ‖Complex.exp (-(Complex.I * (t : ℂ))) - 1‖ ^ 2 ≤ |t| ^ 2 := by rw [h2, sq_abs]; exact h3
  have h0 := norm_nonneg (Complex.exp (-(Complex.I * (t : ℂ))) - 1)
  by_contra hc
  push Not at hc
  nlinarith [abs_nonneg t]

end Conc2

end L6

namespace L6
open L9 L7

section Final
variable {L : ℕ}

theorem fU_zz11 (a : Fin L → ℝ) (S : Finset (Fin L)) :
    fU a (zz 1 1 S) = Complex.exp (-(Complex.I * (((∑ j ∈ S, a j : ℝ)) : ℂ))) := by
  unfold fU
  congr 1
  have : ∀ j : Fin L, ((a j : ℝ) : ℂ) * (if zz 1 1 S (j, 0) = 1 ∧ zz 1 1 S (j, 1) = 1 then 1 else 0) =
      if j ∈ S then ((a j : ℝ) : ℂ) else 0 := by
    intro j
    unfold zz
    by_cases hj : j ∈ S <;> simp [hj]
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  push_cast
  ring

theorem wjensen {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1) (x : Fin k → ℝ)
    (hx : 0 ≤ ∑ r, p r * x r ^ 2) : ∑ r, p r * |x r| ≤ Real.sqrt (∑ r, p r * x r ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => Real.sqrt (p r)) (fun r => Real.sqrt (p r) * |x r|)
  have e1 : ∀ r, Real.sqrt (p r) * (Real.sqrt (p r) * |x r|) = p r * |x r| := by
    intro r; rw [← mul_assoc, Real.mul_self_sqrt (hp0 r)]
  have e2 : ∀ r, Real.sqrt (p r) ^ 2 = p r := fun r => Real.sq_sqrt (hp0 r)
  have e3 : ∀ r, (Real.sqrt (p r) * |x r|) ^ 2 = p r * x r ^ 2 := by
    intro r; rw [mul_pow, Real.sq_sqrt (hp0 r), sq_abs]
  simp only [e1, e2, e3, hp1, one_mul] at h
  exact h

theorem wjensenS {L : ℕ} (P : (Fin L → ℤˣ) → ℝ) (hp0 : ∀ r, 0 ≤ P r) (hp1 : ∑ r, P r = 1) (x : (Fin L → ℤˣ) → ℝ) :
    ∑ r, P r * |x r| ≤ Real.sqrt (∑ r, P r * x r ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => Real.sqrt (P r)) (fun r => Real.sqrt (P r) * |x r|)
  have e1 : ∀ r, Real.sqrt (P r) * (Real.sqrt (P r) * |x r|) = P r * |x r| := by
    intro r; rw [← mul_assoc, Real.mul_self_sqrt (hp0 r)]
  have e2 : ∀ r, Real.sqrt (P r) ^ 2 = P r := fun r => Real.sq_sqrt (hp0 r)
  have e3 : ∀ r, (Real.sqrt (P r) * |x r|) ^ 2 = P r * x r ^ 2 := by
    intro r; rw [mul_pow, Real.sq_sqrt (hp0 r), sq_abs]
  simp only [e1, e2, e3, hp1, one_mul] at h
  exact h

theorem conc (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (hν : ν = 1 ∨ ν = -1) :
    ∑ s, Pnu a ϵ K ν s * ‖fU a (zz 1 1 (Ssub K s)) -
      Complex.exp (-(Complex.I * ((pnu a ϵ K ν * tailMass a K : ℝ) : ℂ)))‖ ≤
      Real.sqrt ((∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val), a j ^ 2) / 4) := by
  have h1 : ∀ s, ‖fU a (zz 1 1 (Ssub K s)) - Complex.exp (-(Complex.I * ((pnu a ϵ K ν * tailMass a K : ℝ) : ℂ)))‖ ≤
      |∑ j, ycen a ϵ K ν j (s j)| := by
    intro s
    rw [fU_zz11, ← theta_eq]
    exact exp_diff _ _
  have h2 : ∑ s, Pnu a ϵ K ν s * ‖fU a (zz 1 1 (Ssub K s)) -
      Complex.exp (-(Complex.I * ((pnu a ϵ K ν * tailMass a K : ℝ) : ℂ)))‖ ≤
      ∑ s, Pnu a ϵ K ν s * |∑ j, ycen a ϵ K ν j (s j)| :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h1 s) (Pnu_nonneg a ha ϵ K ν s))
  refine le_trans h2 (le_trans (wjensenS _ (Pnu_nonneg a ha ϵ K ν) (Pnu_sum a ϵ K ν) _) ?_)
  exact Real.sqrt_le_sqrt (var_bound a ϵ K ν hν)

theorem hf_le_min (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : L8.hf p q ≤ min p q := by
  unfold L8.hf
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h | h
  · rw [← h]; simp; exact ⟨hp, hq⟩
  · rw [div_le_iff₀ h]
    rcases le_total p q with hpq | hpq
    · rw [min_eq_left hpq]; nlinarith
    · rw [min_eq_right hpq]; nlinarith

theorem dist_r (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ)
    (hη0 : 0 ≤ signBias a ϵ K) (hη1 : signBias a ϵ K ≤ 1)
    (B : Finset (Fin L)) (hB : ∀ j ∈ B, K ≤ j.val) (F : Finset (Fin L) → ℂ) (c₁ c₂ : ℂ) :
    (1 - signBias a ϵ K ^ 2) ^ B.card * (1 / 2) * ‖c₁ - c₂‖ ≤
      ∑ A ∈ B.powerset, (margW a ϵ K 1 B A * ‖F A - c₁‖ + margW a ϵ K (-1) B A * ‖F A - c₂‖) := by
  have h := hf_sum a ha ϵ K hη0 hη1 B hB
  calc (1 - signBias a ϵ K ^ 2) ^ B.card * (1 / 2) * ‖c₁ - c₂‖
      ≤ (∑ A ∈ B.powerset, L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A)) * ‖c₁ - c₂‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ∑ A ∈ B.powerset, L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) * ‖c₁ - c₂‖ := Finset.sum_mul _ _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun A _ => ?_)
        have hm := hf_le_min _ _ (margW_nonneg a ha ϵ K 1 B A) (margW_nonneg a ha ϵ K (-1) B A)
        have htri : ‖c₁ - c₂‖ ≤ ‖F A - c₁‖ + ‖F A - c₂‖ := by
          calc ‖c₁ - c₂‖ = ‖(F A - c₂) - (F A - c₁)‖ := by ring_nf
            _ ≤ ‖F A - c₂‖ + ‖F A - c₁‖ := norm_sub_le _ _
            _ = ‖F A - c₁‖ + ‖F A - c₂‖ := add_comm _ _
        have h0 : 0 ≤ L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) :=
          L8.hf_nonneg _ _ (margW_nonneg a ha ϵ K 1 B A) (margW_nonneg a ha ϵ K (-1) B A)
        have h1 : L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) ≤ margW a ϵ K 1 B A := le_trans hm (min_le_left _ _)
        have h2 : L8.hf (margW a ϵ K 1 B A) (margW a ϵ K (-1) B A) ≤ margW a ϵ K (-1) B A := le_trans hm (min_le_right _ _)
        nlinarith [norm_nonneg (F A - c₁), norm_nonneg (F A - c₂), mul_le_mul_of_nonneg_left htri h0,
          mul_le_mul_of_nonneg_right h1 (norm_nonneg (F A - c₁)), mul_le_mul_of_nonneg_right h2 (norm_nonneg (F A - c₂))]

end Final

end L6

namespace L6
open L9 L7

section Final2
variable {L : ℕ}

theorem perS (a : Fin L → ℝ) (ϵ : ℝ) (E : Op (QX L) → Op (QX L)) (k : ℕ) (p : Fin k → ℝ)
    (m : Fin k → ℕ) (W : (r : Fin k) → Circuit (QX L ⊕ Fin (m r))) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1)
    (hEq : ∀ ρ, E ρ = ∑ r, ((p r : ℝ) : ℂ) • dilationChannel (W r) ρ)
    (happ : ∀ ρ : Op (QX L), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ)
    (τ : Fin k → Finset (Fin L)) (F : Fin k → Finset (Fin L) → ℂ)
    (hF : ∀ r, ∀ S : Finset (Fin L), ∀ c : ℂ, ‖c‖ = 1 → ‖F r (S ∩ τ r) - c‖ ≤
      6 * (‖gW (m r) (W r) (zz 1 1 S) * gW (m r) (W r) (zz 0 0 S) - c‖ +
        ‖gW (m r) (W r) (zz 1 0 S) * gW (m r) (W r) (zz 0 1 S) - 1‖))
    (S : Finset (Fin L)) :
    ∑ r, p r * ‖F r (S ∩ τ r) - fU a (zz 1 1 S)‖ ≤ 48 * Real.sqrt ϵ := by
  set c := fU a (zz 1 1 S) with hcdef
  have hc : ‖c‖ = 1 := fU_norm a _
  set g : Fin k → (QX L → Fin 2) → ℂ := fun r w => gW (m r) (W r) w with hg
  have hgn : ∀ r w, ‖g r w‖ ≤ 1 := fun r w => gW_norm (m r) (W r) w
  -- averaged L1 bounds
  have havg : ∀ w : QX L → Fin 2, ∑ r, p r * ‖g r w - fU a w‖ ≤ 2 * Real.sqrt ϵ := by
    intro w
    have hfg := fg_all a ϵ E k p m W hp0 hp1 hEq happ w
    have hsq := sq_bound p hp0 hp1 (fU a w) (fU_norm a w) (fun r => g r w) (fun r => hgn r w) (2 * ϵ) hfg
    have hj := wjensen p hp0 hp1 (fun r => ‖g r w - fU a w‖) (Finset.sum_nonneg (fun r _ => mul_nonneg (hp0 r) (sq_nonneg _)))
    simp only [abs_norm] at hj
    have hϵ : 0 ≤ ϵ := by
      have := le_trans (norm_nonneg _) hfg; linarith
    calc ∑ r, p r * ‖g r w - fU a w‖ ≤ Real.sqrt (∑ r, p r * ‖g r w - fU a w‖ ^ 2) := hj
      _ ≤ Real.sqrt (2 * (2 * ϵ)) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt ϵ := by
        rw [show 2 * (2 * ϵ) = 2 ^ 2 * ϵ by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h00 := havg (zz 0 0 S)
  have h10 := havg (zz 1 0 S)
  have h01 := havg (zz 0 1 S)
  have h11 := havg (zz 1 1 S)
  rw [fU_zz_ne a S 0 0 (Or.inl rfl)] at h00
  rw [fU_zz_ne a S 1 0 (Or.inr rfl)] at h10
  rw [fU_zz_ne a S 0 1 (Or.inl rfl)] at h01
  have hterm : ∀ r, ‖F r (S ∩ τ r) - c‖ ≤ 6 * (‖g r (zz 1 1 S) - c‖ + ‖g r (zz 0 0 S) - 1‖ +
      ‖g r (zz 1 0 S) - 1‖ + ‖g r (zz 0 1 S) - 1‖) := by
    intro r
    refine le_trans (hF r S c hc) ?_
    have e1 : ‖g r (zz 1 1 S) * g r (zz 0 0 S) - c‖ ≤ ‖g r (zz 1 1 S) - c‖ + ‖g r (zz 0 0 S) - 1‖ := by
      have : g r (zz 1 1 S) * g r (zz 0 0 S) - c = (g r (zz 1 1 S) - c) * g r (zz 0 0 S) + c * (g r (zz 0 0 S) - 1) := by ring
      rw [this]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, hc, one_mul]
      have := hgn r (zz 0 0 S)
      have h0 := norm_nonneg (g r (zz 1 1 S) - c)
      nlinarith
    have e2 : ‖g r (zz 1 0 S) * g r (zz 0 1 S) - 1‖ ≤ ‖g r (zz 1 0 S) - 1‖ + ‖g r (zz 0 1 S) - 1‖ := by
      have : g r (zz 1 0 S) * g r (zz 0 1 S) - 1 = (g r (zz 1 0 S) - 1) * g r (zz 0 1 S) + (g r (zz 0 1 S) - 1) := by ring
      rw [this]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul]
      have := hgn r (zz 0 1 S)
      have h0 := norm_nonneg (g r (zz 1 0 S) - 1)
      nlinarith
    simp only [hg] at e1 e2 ⊢
    linarith
  calc ∑ r, p r * ‖F r (S ∩ τ r) - c‖
      ≤ ∑ r, p r * (6 * (‖g r (zz 1 1 S) - c‖ + ‖g r (zz 0 0 S) - 1‖ + ‖g r (zz 1 0 S) - 1‖ + ‖g r (zz 0 1 S) - 1‖)) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hterm r) (hp0 r))
    _ = 6 * (∑ r, p r * ‖g r (zz 1 1 S) - c‖ + ∑ r, p r * ‖g r (zz 0 0 S) - 1‖ +
          ∑ r, p r * ‖g r (zz 1 0 S) - 1‖ + ∑ r, p r * ‖g r (zz 0 1 S) - 1‖) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
    _ ≤ 6 * (2 * Real.sqrt ϵ + 2 * Real.sqrt ϵ + 2 * Real.sqrt ϵ + 2 * Real.sqrt ϵ) := by
        have := h11; rw [← hcdef] at this
        linarith
    _ = 48 * Real.sqrt ϵ := by ring

end Final2

end L6

namespace L6
open L9 L7

theorem exp_lower (x y : ℝ) (h : |x - y| ≤ 1) :
    9 / 10 * |x - y| ≤ ‖Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (-(Complex.I * (y : ℂ)))‖ := by
  have e : Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (-(Complex.I * (y : ℂ))) =
      Complex.exp (-(Complex.I * (y : ℂ))) * (Complex.exp (-(Complex.I * ((x - y : ℝ) : ℂ))) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul]
  have h1 : ‖Complex.exp (-(Complex.I * (y : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, one_mul]
  set t := x - y
  have h2 : ‖Complex.exp (-(Complex.I * (t : ℂ))) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
    have : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [Real.cos_neg, Real.sin_neg]
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  have hb := Real.cos_bound (x := t) h
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have h4 : |t| ^ 4 ≤ |t| ^ 2 := by
    have := abs_nonneg t
    have h' : |t| ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h3 : (81 / 100) * |t| ^ 2 ≤ 2 - 2 * Real.cos t := by
    have := (abs_le.mp hb).2
    nlinarith
  have h0 := norm_nonneg (Complex.exp (-(Complex.I * (t : ℂ))) - 1)
  have habs := abs_nonneg t
  by_contra hc
  push Not at hc
  nlinarith

end L6

theorem solution :
    ∃ ϵ₀ > (0 : ℝ), ∃ C_t > (0 : ℝ), ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∀ (G : ℕ) (E : Op (Fin L × Fin 2) → Op (Fin L × Fin 2)), IsGateChannel G E →
      (∀ ρ : Op (Fin L × Fin 2), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ) →
      ∀ Kstar : ℕ, IsSplitArgmin a ϵ Kstar →
      C_t * tailMass a Kstar ^ 2 / ϵ ≤ (G : ℝ) + 1 := by
  refine ⟨1 / 10 ^ 6, by norm_num, 1 / 10 ^ 7, by norm_num, ?_⟩
  intro L a ha ϵ hϵ hϵ0 G E hE happ K hK
  obtain ⟨k, p, m, W, hp0, hp1, hW, hEq⟩ := hE
  set lam := tailMass a K with hlamdef
  have hlam0 : 0 ≤ lam := Finset.sum_nonneg (fun i _ => (ha.2.1 i).le)
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  rcases eq_or_lt_of_le hlam0 with hl | hl
  · rw [← hl]; norm_num; positivity
  have hs0 : 0 < Real.sqrt ϵ := Real.sqrt_pos.mpr hϵ
  have hsq : Real.sqrt ϵ ^ 2 = ϵ := Real.sq_sqrt hϵ.le
  have hsle : Real.sqrt ϵ ≤ 1 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  set ϵ' := (1000 / 16 : ℝ) ^ 2 * ϵ with hϵ'
  have hsq' : Real.sqrt ϵ' = (1000 / 16) * Real.sqrt ϵ := by
    rw [hϵ', Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  by_cases hbig : 1 / 2 ≤ 16 * Real.sqrt ϵ' / lam
  · rw [hsq', le_div_iff₀ hl] at hbig
    have h1 : lam ≤ 2000 * Real.sqrt ϵ := by linarith
    have h2 : lam ^ 2 ≤ 4 * 10 ^ 6 * ϵ := by nlinarith
    rw [div_le_iff₀ hϵ]
    nlinarith
  push Not at hbig
  set η := signBias a ϵ' K with hηdef
  have hη : η = 1000 * Real.sqrt ϵ / lam := by
    rw [hηdef]; unfold signBias; rw [← hlamdef, if_neg hl.ne', min_eq_left hbig.le, hsq']; ring
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    have : η < 1 / 2 := by rw [hη]; rw [hsq'] at hbig; linarith [show 16 * ((1000 / 16) * Real.sqrt ϵ) / lam = 1000 * Real.sqrt ϵ / lam by ring]
    linarith
  -- per-circuit data
  have hF := fun r => L6.circuit_F (m r) (W r)
  choose τ F hτ hFn hFb using hF
  set B : Fin k → Finset (Fin L) := fun r => (τ r).filter (fun j => K ≤ j.val) with hBdef
  have hBt : ∀ r, ∀ j ∈ B r, K ≤ j.val := fun r j hj => (Finset.mem_filter.mp hj).2
  have hBc : ∀ r, (B r).card ≤ 2 * G := by
    intro r
    have h1 : (B r).card ≤ (τ r).card := Finset.card_filter_le _ _
    have h2 := L7.touched_card (W r)
    have h3 := hW r
    have h4 := hτ r
    omega
  have hSB : ∀ r s, L6.Ssub K s ∩ τ r = L6.Ssub K s ∩ B r := by
    intro r s
    ext j
    simp only [Finset.mem_inter, L6.Ssub, Finset.mem_filter, Finset.mem_univ, true_and, hBdef]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, h1.1⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  have h5 := (HamSimOptLB.lemma_5 L a ha.1 ha.2.1 ϵ hϵ K hK).1
  set cc : ℤˣ → ℂ := fun ν => Complex.exp (-(Complex.I * ((L6.pnu a ϵ' K ν * lam : ℝ) : ℂ))) with hcc
  have hconc : ∀ ν : ℤˣ, ν = 1 ∨ ν = -1 → ∑ s, L6.Pnu a ϵ' K ν s * ‖L6.fU a (L6.zz 1 1 (L6.Ssub K s)) - cc ν‖ ≤
      Real.sqrt ϵ / 2 := by
    intro ν hν
    refine le_trans (L6.conc a ha.2.1 ϵ' K ν hν) ?_
    rw [show Real.sqrt ϵ / 2 = Real.sqrt (ϵ / 4) by
      rw [Real.sqrt_div hϵ.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnu : ∀ ν : ℤˣ, ν = 1 ∨ ν = -1 →
      ∑ r, p r * ∑ A ∈ (B r).powerset, L6.margW a ϵ' K ν (B r) A * ‖F r A - cc ν‖ ≤
        48 * Real.sqrt ϵ + Real.sqrt ϵ / 2 := by
    intro ν hν
    have hm : ∀ r, ∑ A ∈ (B r).powerset, L6.margW a ϵ' K ν (B r) A * ‖F r A - cc ν‖ =
        ∑ s, L6.Pnu a ϵ' K ν s * ‖F r (L6.Ssub K s ∩ τ r) - cc ν‖ := by
      intro r
      rw [← L6.marginal a ϵ' K ν (B r) (hBt r) (fun A => ‖F r A - cc ν‖)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hSB r s]
    simp_rw [hm]
    have hswap : ∑ r, p r * ∑ s, L6.Pnu a ϵ' K ν s * ‖F r (L6.Ssub K s ∩ τ r) - cc ν‖ =
        ∑ s, L6.Pnu a ϵ' K ν s * ∑ r, p r * ‖F r (L6.Ssub K s ∩ τ r) - cc ν‖ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => by ring))
    rw [hswap]
    have hper : ∀ s, ∑ r, p r * ‖F r (L6.Ssub K s ∩ τ r) - cc ν‖ ≤
        48 * Real.sqrt ϵ + ‖L6.fU a (L6.zz 1 1 (L6.Ssub K s)) - cc ν‖ := by
      intro s
      have h1 := L6.perS a ϵ E k p m W hp0 hp1 hEq happ τ F hFb (L6.Ssub K s)
      calc ∑ r, p r * ‖F r (L6.Ssub K s ∩ τ r) - cc ν‖
          ≤ ∑ r, p r * (‖F r (L6.Ssub K s ∩ τ r) - L6.fU a (L6.zz 1 1 (L6.Ssub K s))‖ +
              ‖L6.fU a (L6.zz 1 1 (L6.Ssub K s)) - cc ν‖) := by
            refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (hp0 r))
        _ = ∑ r, p r * ‖F r (L6.Ssub K s ∩ τ r) - L6.fU a (L6.zz 1 1 (L6.Ssub K s))‖ +
              ‖L6.fU a (L6.zz 1 1 (L6.Ssub K s)) - cc ν‖ := by
            rw [Finset.sum_congr rfl (fun r _ => mul_add (p r) _ _), Finset.sum_add_distrib, ← Finset.sum_mul,
              hp1, one_mul]
        _ ≤ _ := by linarith
    calc ∑ s, L6.Pnu a ϵ' K ν s * ∑ r, p r * ‖F r (L6.Ssub K s ∩ τ r) - cc ν‖
        ≤ ∑ s, L6.Pnu a ϵ' K ν s * (48 * Real.sqrt ϵ + ‖L6.fU a (L6.zz 1 1 (L6.Ssub K s)) - cc ν‖) :=
          Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hper s) (L6.Pnu_nonneg a ha.2.1 ϵ' K ν s))
      _ = 48 * Real.sqrt ϵ + ∑ s, L6.Pnu a ϵ' K ν s * ‖L6.fU a (L6.zz 1 1 (L6.Ssub K s)) - cc ν‖ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, L6.Pnu_sum, one_mul]
      _ ≤ 48 * Real.sqrt ϵ + Real.sqrt ϵ / 2 := by linarith [hconc ν hν]
  have hq0 : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hq1 : 1 - η ^ 2 ≤ 1 := by nlinarith
  have hd : ∀ r, (1 - η ^ 2) ^ (2 * G) * (1 / 2) * ‖cc 1 - cc (-1)‖ ≤
      ∑ A ∈ (B r).powerset, (L6.margW a ϵ' K 1 (B r) A * ‖F r A - cc 1‖ +
        L6.margW a ϵ' K (-1) (B r) A * ‖F r A - cc (-1)‖) := by
    intro r
    refine le_trans ?_ (L6.dist_r a ha.2.1 ϵ' K hη0 hη1 (B r) (hBt r) (F r) (cc 1) (cc (-1)))
    have := pow_le_pow_of_le_one hq0 hq1 (hBc r)
    have hn := norm_nonneg (cc 1 - cc (-1))
    nlinarith
  have htot : (1 - η ^ 2) ^ (2 * G) * (1 / 2) * ‖cc 1 - cc (-1)‖ ≤ 97 * Real.sqrt ϵ := by
    calc (1 - η ^ 2) ^ (2 * G) * (1 / 2) * ‖cc 1 - cc (-1)‖
        = ∑ r, p r * ((1 - η ^ 2) ^ (2 * G) * (1 / 2) * ‖cc 1 - cc (-1)‖) := by
          rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ ∑ r, p r * ∑ A ∈ (B r).powerset, (L6.margW a ϵ' K 1 (B r) A * ‖F r A - cc 1‖ +
            L6.margW a ϵ' K (-1) (B r) A * ‖F r A - cc (-1)‖) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hd r) (hp0 r))
      _ = ∑ r, p r * ∑ A ∈ (B r).powerset, L6.margW a ϵ' K 1 (B r) A * ‖F r A - cc 1‖ +
            ∑ r, p r * ∑ A ∈ (B r).powerset, L6.margW a ϵ' K (-1) (B r) A * ‖F r A - cc (-1)‖ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ (48 * Real.sqrt ϵ + Real.sqrt ϵ / 2) + (48 * Real.sqrt ϵ + Real.sqrt ϵ / 2) :=
          add_le_add (hnu 1 (Or.inl rfl)) (hnu (-1) (Or.inr rfl))
      _ = 97 * Real.sqrt ϵ := by ring
  have hdiff : L6.pnu a ϵ' K 1 * lam - L6.pnu a ϵ' K (-1) * lam = 1000 * Real.sqrt ϵ := by
    unfold L6.pnu
    rw [← hηdef, hη]
    field_simp
    push_cast
    ring
  have hccl : 9 / 10 * (1000 * Real.sqrt ϵ) ≤ ‖cc 1 - cc (-1)‖ := by
    have h := L6.exp_lower (L6.pnu a ϵ' K 1 * lam) (L6.pnu a ϵ' K (-1) * lam)
      (by rw [hdiff, abs_of_pos (by positivity)]; linarith)
    rw [hdiff, abs_of_pos (by positivity)] at h
    exact h
  have hpow : (1 - η ^ 2) ^ (2 * G) ≤ 194 / 900 := by
    have h1 : (1 - η ^ 2) ^ (2 * G) * (1 / 2) * (9 / 10 * (1000 * Real.sqrt ϵ)) ≤ 97 * Real.sqrt ϵ := by
      refine le_trans ?_ htot
      have := pow_nonneg hq0 (2 * G)
      nlinarith
    nlinarith
  have hbern : 1 + ((2 * G : ℕ) : ℝ) * (-(η ^ 2)) ≤ (1 + -(η ^ 2)) ^ (2 * G) :=
    one_add_mul_le_pow (by nlinarith) (2 * G)
  rw [← sub_eq_add_neg] at hbern
  push_cast at hbern
  have h7 : (706 / 900 : ℝ) ≤ 2 * G * η ^ 2 := by nlinarith
  rw [hη, div_pow, mul_pow, hsq] at h7
  have h8 : (706 / 900 : ℝ) * lam ^ 2 ≤ 2 * G * (1000 ^ 2 * ϵ) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h7; linarith
  rw [div_le_iff₀ hϵ]
  nlinarith
