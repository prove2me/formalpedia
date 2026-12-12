-- Prove2me | solution 1 for GaussRepeaterNoGo.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T10:43:31.369047+00:00
-- url     : https://prove2.me/submissions/584049b4-4093-4b05-8561-e8f5f7f8fe43

import Theorems.hex_31.hex_cb.Thm_QAlgorithms_Papers_Independent_Frontier30_P08_physicality_williamson
import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic)
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo

private theorem repeater_cplx_mul {m n o : Type} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

end GaussRepeaterNoGo

open scoped Matrix MatrixOrder ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic Omega)

namespace GaussRepeaterNoGo

private theorem repeater_dsum_mul {K : Type} [Semiring K] {A B : Type} [Fintype A] [Fintype B]
    (P Q : Matrix (A × Fin 2) (A × Fin 2) K) (R S : Matrix (B × Fin 2) (B × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P*Q) (R*S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem repeater_dsum_transpose {K : Type} [Zero K] {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) K) (Q : Matrix (B × Fin 2) (B × Fin 2) K) :
    (dsum P Q).transpose = dsum P.transpose Q.transpose := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> rfl

private theorem repeater_dsum_one {K : Type} [Zero K] [One K] {A B : Type}
    [DecidableEq A] [DecidableEq B] :
    dsum (1 : Matrix (A × Fin 2) (A × Fin 2) K) (1 : Matrix (B × Fin 2) (B × Fin 2) K) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, Matrix.one_apply, Prod.ext_iff]

private theorem repeater_omega_dsum {A B : Type} [DecidableEq A] [DecidableEq B] :
    Omega (A ⊕ B) = dsum (Omega A) (Omega B) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Omega, dsum]

private theorem repeater_omega_skew {B : Type} [DecidableEq B] :
    (Omega B).transpose = -Omega B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    by_cases h : i = j <;> simp [Omega, h, eq_comm]

private theorem repeater_omega_sq {B : Type} [Fintype B] [DecidableEq B] :
    Omega B * Omega B = -1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Omega, Matrix.one_apply, Prod.ext_iff,
      ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> split_ifs <;> simp_all

private theorem repeater_posValid {I : Type} [Fintype I] [DecidableEq I]
    (V : OscillatorCovariance I) (hV : (cplx V - Complex.I • cplx (Omega I)).PosSemidef) :
    IsValidCov V := by
  have hHerm := hV.isHermitian
  have hVt : V.transpose = V := by
    ext i j
    have h := congrArg (fun M : Matrix (I × Fin 2) (I × Fin 2) ℂ => (M i j).re) hHerm
    simpa [Matrix.conjTranspose_apply, Complex.star_def, repeater_cplx_apply, Complex.mul_re] using h
  refine ⟨hVt, ?_⟩
  have h := hV.transpose
  have he : (cplx V - Complex.I • cplx (Omega I)).transpose =
      cplx V + Complex.I • cplx (Omega I) := by
    ext i j
    have h1 := congrArg (fun T : OscillatorCovariance I => T i j) hVt
    have h2 := congrArg (fun T : OscillatorCovariance I => T i j) (repeater_omega_skew (B := I))
    change V j i = V i j at h1
    change Omega I j i = -Omega I i j at h2
    simp [repeater_cplx_apply, h1, h2]
  rw [he] at h
  exact h

private theorem repeater_cplx_neg {m n : Type} (V : Matrix m n ℝ) :
    cplx (-V) = -cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_transpose {m n : Type} (V : Matrix m n ℝ) :
    cplx V.transpose = (cplx V)ᴴ := by
  ext i j
  simp [repeater_cplx_apply, Matrix.conjTranspose_apply, Complex.star_def]

private theorem repeater_cplx_one {m : Type} [DecidableEq m] :
    cplx (1 : Matrix m m ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [repeater_cplx_apply, Matrix.one_apply, h]

private theorem repeater_cplx_dsum {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) ℝ) (Q : Matrix (B × Fin 2) (B × Fin 2) ℝ) :
    cplx (dsum P Q) = dsum (cplx P) (cplx Q) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, repeater_cplx_apply]

private theorem repeater_cplx_scale {m n : Type} (c : ℝ) (V : Matrix m n ℝ) :
    cplx (c • V) = (c : ℂ) • cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_sub {m n : Type} (P Q : Matrix m n ℝ) :
    cplx (P-Q) = cplx P - cplx Q := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_dsum_pos {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Q : Matrix (B × Fin 2) (B × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) Q).PosSemidef := by
  let J : Matrix ((A ⊕ B) × Fin 2) (B × Fin 2) ℂ := fun i j =>
    match i.1 with
    | .inl _ => 0
    | .inr b => (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) (b,i.2) j
  have hin (i : (A ⊕ B) × Fin 2) (j : B × Fin 2) :
      (J * Q) i j = match i.1 with | .inl _ => 0 | .inr b => Q (b,i.2) j := by
    obtain ⟨i,k⟩ := i
    rw [Matrix.mul_apply]
    rcases i <;> simp [J, Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h := hQ.mul_mul_conjTranspose_same J
  convert h using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  simp only [hin, Matrix.conjTranspose_apply]
  rcases i <;> rcases j <;>
    simp [J, dsum, Matrix.one_apply, mul_ite, apply_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

open QAlgorithms.Papers.Independent.Frontier30.P08 in
private theorem repeater_pure_witness {B : Type} [Fintype B] [DecidableEq B]
    (Δ : OscillatorCovariance B) (hΔ : IsValidCov Δ) :
    ∃ S : Matrix (B × Fin 2) (B × Fin 2) ℝ,
      IsSymplectic S ∧ (cplx Δ - cplx (S * S.transpose)).PosSemidef := by
  classical
  cases isEmpty_or_nonempty B
  · refine ⟨1, ?_, ?_⟩
    · unfold IsSymplectic
      simp
    · rw [show cplx Δ - cplx ((1 : OscillatorCovariance B) * (1 : OscillatorCovariance B).transpose) =
        0 from Subsingleton.elim _ _]
      exact Matrix.PosSemidef.zero
  · let n := Fintype.card B
    have hn : 0 < n := Fintype.card_pos
    let eB := Fintype.equivFin B
    let e := Equiv.prodCongr eB (Equiv.refl (Fin 2))
    let Δ₀ : Matrix (QuadratureIndex n) (QuadratureIndex n) ℝ := Δ.submatrix e.symm e.symm
    have hω : (Omega B).submatrix e.symm e.symm = interleavedSymplecticForm n := by
      ext ⟨i,k⟩ ⟨j,l⟩
      have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
        simp [Omega, interleavedSymplecticForm, e, Matrix.submatrix_apply]
    have hΔ₀ : quantumCovariance Δ₀ := by
      have hh := hΔ.2.submatrix e.symm
      unfold quantumCovariance
      rw [← hω]
      exact hh
    have hΔ₀t : Δ₀.transpose = Δ₀ := by
      unfold Δ₀
      rw [Matrix.transpose_submatrix, hΔ.1]
    obtain ⟨_, ν, S₀, hν, hS₀, hD⟩ := (physicality_williamson n hn Δ₀ hΔ₀t).mp hΔ₀
    let S := S₀.submatrix e e
    have hω' : (interleavedSymplecticForm n).submatrix e e = Omega B := by
      rw [← hω]
      ext i j
      simp
    have heq : Δ₀.submatrix e e = Δ := by ext i j; simp [Δ₀]
    refine ⟨S, ?_, ?_⟩
    · unfold IsSymplectic S
      rw [← hω', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv (e₂ := e),
        Matrix.submatrix_mul_equiv (e₂ := e), hS₀]
    · have hd : (diagonal fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal (fun i => (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (hν i.1)))
      have hmat : diagonal (fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)) =
          cplx (williamsonDiagonal ν) - 1 := by
        ext i j
        by_cases hh : i = j <;> simp [hh, williamsonDiagonal, repeater_cplx_apply, Matrix.one_apply]
      have hh0 :
          cplx S₀ * diagonal (fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)) * (cplx S₀)ᴴ =
          cplx Δ₀ - cplx (S₀ * S₀.transpose) := by
        rw [hmat, ← repeater_cplx_one, ← repeater_cplx_sub (williamsonDiagonal ν) 1,
          ← repeater_cplx_transpose, ← repeater_cplx_mul S₀,
          ← repeater_cplx_mul, Matrix.mul_sub, Matrix.sub_mul, mul_one, ← hD,
          repeater_cplx_sub]
      have hp := (hd.mul_mul_conjTranspose_same (cplx S₀)).submatrix e
      rw [hh0] at hp
      convert hp using 1
      change cplx Δ - cplx (S * S.transpose) =
        cplx (Δ₀.submatrix e e) - cplx ((S₀ * S₀.transpose).submatrix e e)
      rw [heq, ← Matrix.submatrix_mul_equiv (e₂ := e), ← Matrix.transpose_submatrix]

end GaussRepeaterNoGo

set_option maxHeartbeats 1500000
namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Lemma 5, p. 3 (corrected: `γ > 0`): every `1/γ`-extendable Gaussian state
`ρ_AB` (QCM `V`, first moments `d`) equals `(id_A ⊗ (S ∘ A_γ))(σ_AB)` for a Gaussian state `σ_AB`
(QCM `Vσ`, first moments `dσ`) and a Gaussian unitary `S` on `B` (symplectic matrix `S`,
displacement `δ`): `V = (I_A ⊕ S)(attenB γ Vσ)(I_A ⊕ S)ᵀ` and
`d = (I_A ⊕ S)(I_A ⊕ √γ I_B) dσ + (0_A ⊕ δ)`. Gaussian states are determined by `(d, V)` with
`V` a QCM, and Gaussian unitaries act by `(S, δ)`. -/
theorem _root_.solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (γ : ℝ) (hγ : 0 < γ) (V : OscillatorCovariance (A ⊕ B)) (d : (A ⊕ B) × Fin 2 → ℝ)
    (hV : FracExt V γ) :
    ∃ (Vσ : OscillatorCovariance (A ⊕ B)) (dσ : (A ⊕ B) × Fin 2 → ℝ)
      (S : Matrix (B × Fin 2) (B × Fin 2) ℝ) (δ : B × Fin 2 → ℝ),
      IsValidCov Vσ ∧ IsSymplectic S ∧
      V = liftB S * attenB γ Vσ * (liftB S).transpose ∧
      d = (liftB S).mulVec
          ((liftB (Real.sqrt γ • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ))).mulVec dσ) +
        embedB δ := by
  obtain ⟨hγ₀,hγ₁,Δ,hΔ,hP⟩ := hV
  obtain ⟨S,hS,hSΔ⟩ := repeater_pure_witness Δ hΔ
  let a := Real.sqrt γ
  have ha : 0 < a := Real.sqrt_pos.2 hγ
  have hsquare : a*a = γ := Real.mul_self_sqrt hγ.le
  let T := Omega B * S.transpose * (-Omega B)
  have hST : S*T = 1 := by
    unfold T
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, Matrix.mul_neg, repeater_omega_sq, neg_neg]
  let L : OscillatorCovariance (A ⊕ B) := liftB (a • S)
  let R : OscillatorCovariance (A ⊕ B) := liftB (a⁻¹ • T)
  let K : OscillatorCovariance (A ⊕ B) :=
    liftB (a • (1 : OscillatorCovariance B))
  let N : OscillatorCovariance (A ⊕ B) :=
    dsum (0 : OscillatorCovariance A) ((1-γ) • (S*S.transpose))
  have hLR : L * R = 1 := by
    unfold L R liftB
    rw [repeater_dsum_mul, Matrix.smul_mul, Matrix.mul_smul, hST, smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul, one_mul, repeater_dsum_one]
  have hRL : R*L = 1 := mul_eq_one_comm.mp hLR
  have hKS : K.transpose = K := by
    unfold K liftB
    rw [repeater_dsum_transpose]
    simp
  have hSK : liftB S * K = L := by
    unfold K L liftB
    rw [repeater_dsum_mul, Matrix.mul_smul]
    simp
  have hKt : K * (liftB S).transpose = L.transpose := by
    rw [← hSK, Matrix.transpose_mul, hKS]
  change S * Omega B * S.transpose = Omega B at hS
  have hωL : L * Omega (A ⊕ B) * L.transpose =
      dsum (Omega A) (γ • Omega B) := by
    unfold L liftB
    rw [repeater_omega_dsum, repeater_dsum_transpose, repeater_dsum_mul, repeater_dsum_mul]
    simp only [Matrix.transpose_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsquare, one_mul, mul_one, hS]
  have hnoise : liftB S *
      dsum (0 : OscillatorCovariance A) ((1-γ) • (1 : OscillatorCovariance B)) *
      (liftB S).transpose = N := by
    unfold N liftB
    rw [repeater_dsum_transpose, repeater_dsum_mul, repeater_dsum_mul]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  let Vσ : OscillatorCovariance (A ⊕ B) := R*(V-N)*R.transpose
  have hnon : (((1-γ : ℝ) : ℂ) • (cplx Δ - cplx (S*S.transpose))).PosSemidef := by
    have hh := hSΔ.smul (sub_nonneg.mpr hγ₁)
    convert hh using 1
    ext i j
    exact Complex.real_smul.symm
  have hp : (cplx (V-N) - Complex.I • cplx (L * Omega (A ⊕ B) * L.transpose)).PosSemidef := by
    have hh := hP.add (repeater_dsum_pos (A := A) _ hnon)
    convert hh using 1
    rw [hωL, repeater_cplx_sub, repeater_cplx_dsum, repeater_cplx_dsum, repeater_cplx_scale,
      repeater_cplx_scale]
    ext ⟨i,k⟩ ⟨j,l⟩
    rcases i with i | i <;> rcases j with j | j <;> simp [N, dsum, repeater_cplx_apply] <;> ring
  have hΩ : R * (L * Omega (A ⊕ B) * L.transpose) * R.transpose = Omega (A ⊕ B) := by
    rw [← Matrix.mul_assoc R (L * Omega (A ⊕ B)) L.transpose,
      ← Matrix.mul_assoc R L, hRL, one_mul, Matrix.mul_assoc (Omega (A ⊕ B)),
      ← Matrix.transpose_mul, hRL, Matrix.transpose_one, mul_one]
  have hVσ : IsValidCov Vσ := by
    apply repeater_posValid
    have hh := hp.mul_mul_conjTranspose_same (cplx R)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← repeater_cplx_transpose, ← repeater_cplx_mul, ← repeater_cplx_mul,
      ← repeater_cplx_mul, ← repeater_cplx_mul, hΩ] at hh
    exact hh
  refine ⟨Vσ, R.mulVec d, S, 0, hVσ, hS, ?_, ?_⟩
  · rw [attenB]
    change V = liftB S * (K * Vσ * K +
      dsum (0 : OscillatorCovariance A) ((1-γ) • (1 : OscillatorCovariance B))) * (liftB S).transpose
    have hh : liftB S * (K * Vσ * K) * (liftB S).transpose = L * Vσ * L.transpose := by
      calc
        _ = (liftB S * K) * Vσ * (K * (liftB S).transpose) := by noncomm_ring
        _ = _ := by rw [hSK, hKt]
    rw [Matrix.mul_add, Matrix.add_mul, hnoise, hh]
    have he : L * Vσ * L.transpose = V-N := by
      calc
        _ = (L*R) * (V-N) * (R.transpose * L.transpose) := by unfold Vσ; noncomm_ring
        _ = _ := by rw [hLR, ← Matrix.transpose_mul, hLR, Matrix.transpose_one, one_mul, mul_one]
    rw [he, sub_add_cancel]
  · change d = (liftB S).mulVec (K.mulVec (R.mulVec d)) + embedB 0
    have he : embedB (0 : B × Fin 2 → ℝ) = (0 : (A ⊕ B) × Fin 2 → ℝ) := by
      funext ⟨i,k⟩
      rcases i <;> rfl
    rw [he, add_zero, Matrix.mulVec_mulVec, hSK, Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]


end GaussRepeaterNoGo
