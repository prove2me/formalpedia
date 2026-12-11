-- Prove2me | solution 1 for FuchsThesis.Holevo.eq_3_181
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:47:24.420654+00:00
-- url     : https://prove2.me/submissions/46222968-b66d-4e69-946a-ea30ceaa6ae5

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8d.hex_bc.Def_FuchsThesis_Holevo_mixState
import Definitions.hex_b1.hex_78.Def_FuchsThesis_Holevo_eigval
import Definitions.hex_45.hex_83.Def_FuchsThesis_Holevo_eigCoord
import Definitions.hex_e4.hex_43.Def_FuchsThesis_Holevo_lyapInv

open Matrix Unitary FuchsThesis.Holevo
open scoped MatrixOrder ComplexOrder

private theorem fuchs_eigCoord_zero {d : Type} [Fintype d] [DecidableEq d]
    (ρ0 ρ1 : Matrix d d ℂ) (h0 : WildeQIT.IsDensityOperator ρ0)
    (h1 : WildeQIT.IsDensityOperator ρ1) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (j k : d)
    (hz : eigval (mixState ρ0 ρ1 t) j = 0 ∨ eigval (mixState ρ0 ρ1 t) k = 0) :
    eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k = 0 := by
  classical
  let R := mixState ρ0 ρ1 t
  have hRt : R.PosSemidef := (h0.1.smul (sub_nonneg.mpr ht.2.le)).add (h1.1.smul ht.1.le)
  have hR := hRt.isHermitian
  let K := eigCoord R (ρ1 - ρ0)
  have hK : K.IsHermitian := by
    simpa only [K, eigCoord, dif_pos hR, star_eq_conjTranspose] using
      isHermitian_conjTranspose_mul_mul (hR.eigenvectorUnitary : Matrix d d ℂ)
        (h1.1.isHermitian.sub h0.1.isHermitian)
  have hcol (i l : d) (hl : eigval R l = 0) : K i l = 0 := by
    let v : d → ℂ := hR.eigenvectorBasis l
    have hv : R *ᵥ v = 0 := by
      have hel : hR.eigenvalues l = 0 := by simpa only [eigval, dif_pos hR] using hl
      simpa only [v,hel,zero_smul] using hR.mulVec_eigenvectorBasis l
    have hquad : (1 - t) • (star v ⬝ᵥ (ρ0 *ᵥ v)) + t • (star v ⬝ᵥ (ρ1 *ᵥ v)) = 0 := by
      have h := (hRt.dotProduct_mulVec_zero_iff v).mpr hv
      simpa only [R, mixState, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] using h
    have hn₀ := smul_nonneg (sub_nonneg.mpr ht.2.le) (h0.1.dotProduct_mulVec_nonneg v)
    have hn₁ := smul_nonneg ht.1.le (h1.1.dotProduct_mulVec_nonneg v)
    obtain ⟨hz₀,hz₁⟩ := (add_eq_zero_iff_of_nonneg hn₀ hn₁).mp hquad
    have hz0 := (h0.1.dotProduct_mulVec_zero_iff v).mp <|
      (smul_eq_zero.mp hz₀).resolve_left (sub_pos.mpr ht.2).ne'
    have hz1 := (h1.1.dotProduct_mulVec_zero_iff v).mp <|
      (smul_eq_zero.mp hz₁).resolve_left ht.1.ne'
    have hkvec : K *ᵥ Pi.single l 1 = 0 := by
      unfold K eigCoord
      rw [dif_pos hR, ← mulVec_mulVec, hR.eigenvectorUnitary_mulVec, ← mulVec_mulVec]
      change star (hR.eigenvectorUnitary : Matrix d d ℂ) *ᵥ ((ρ1-ρ0) *ᵥ v) = 0
      rw [sub_mulVec, hz1, hz0, sub_zero, mulVec_zero]
    exact congrFun ((mulVec_single_one K l) ▸ hkvec) i
  rcases hz with hj | hk
  · change K j k = 0
    rw [← hK.apply j k, hcol k j hj, star_zero]
  · exact hcol j k hk

theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ0 ρ1 : Matrix d d ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ j k, eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k = 0 →
        eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k = 0) ∧
      (lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0)).IsHermitian ∧
      (1 / 2 : ℂ) • (mixState ρ0 ρ1 t * lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0) +
          lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0) * mixState ρ0 ρ1 t) = ρ1 - ρ0 := by
  classical
  let R := mixState ρ0 ρ1 t
  let Δ := ρ1 - ρ0
  have hRt : R.PosSemidef := (h0.1.smul (sub_nonneg.mpr ht.2.le)).add (h1.1.smul ht.1.le)
  have hR := hRt.isHermitian
  let eigs := eigval R
  have hnn (i : d) : 0 ≤ eigs i := by
    simpa only [eigs,eigval,dif_pos hR] using hRt.eigenvalues_nonneg i
  let K := eigCoord R Δ
  have hnull (i j : d) (h : eigs i + eigs j = 0) : K i j = 0 :=
    fuchs_eigCoord_zero ρ0 ρ1 h0 h1 t ht i j <|
      Or.inl ((add_eq_zero_iff_of_nonneg (hnn i) (hnn j)).mp h).1
  refine ⟨hnull, ?_⟩
  let φ := conjStarAlgAut ℂ (Matrix d d ℂ) hR.eigenvectorUnitary
  let D : Matrix d d ℂ := diagonal fun i => (eigs i : ℂ)
  let N : Matrix d d ℂ := Matrix.of fun i j =>
    if eigs i + eigs j ≠ 0 then ((2 / (eigs i + eigs j) : ℝ) : ℂ) * K i j else 0
  have hK : φ.symm Δ = K := by simp only [φ, K, eigCoord, dif_pos hR, conjStarAlgAut_symm_apply]
  have hKherm : K.IsHermitian := hK ▸ ((h1.1.isHermitian.sub h0.1.isHermitian).isSelfAdjoint.map φ.symm)
  have hN : N.IsHermitian := by
    apply IsHermitian.ext
    intro i j
    by_cases h : eigs i + eigs j = 0
    · simp [N, h, add_comm (eigs j) (eigs i)]
    · simp [N, h, add_comm (eigs j) (eigs i), star_mul', hKherm.apply, mul_comm, add_comm (eigs j : ℂ) (eigs i : ℂ)]
  have hL : lyapInv R Δ = φ N := by simp only [lyapInv, dif_pos hR]; rfl
  have hD : R = φ D := by
    simpa only [D,eigs,eigval,dif_pos hR,φ, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hR.spectral_theorem
  have hsolve : (1/2 : ℂ) • (D * N + N * D) = K := by
    ext i j
    by_cases h : eigs i + eigs j = 0
    · simp [D, N, Matrix.diagonal_mul, Matrix.mul_diagonal, h, hnull i j h]
    · have hc : (eigs i : ℂ) + (eigs j : ℂ) ≠ 0 := by exact_mod_cast h
      simp only [D, N, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.of_apply, if_pos h, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_add]
      field_simp [hc]
  change (lyapInv R Δ).IsHermitian ∧ (1/2 : ℂ) • (R * lyapInv R Δ + lyapInv R Δ * R) = Δ
  rw [hL]
  refine ⟨hN.isSelfAdjoint.map φ, ?_⟩
  calc
    _ = φ ((1/2 : ℂ) • (D * N + N * D)) := by rw [map_smul, map_add, map_mul, map_mul, ← hD]
    _ = Δ := by rw [hsolve, ← hK, φ.apply_symm_apply]
