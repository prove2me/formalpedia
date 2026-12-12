-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P56.maximally_entangled_squashed
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:32:33.319015+00:00
-- url     : https://prove2.me/submissions/4ace6a9a-ed06-47c0-9065-44ced41bc0f7

import Definitions.hex_88.hex_a3.Def_QAlgorithms_Papers_Independent_Intakenext100_P56

noncomputable section

open Matrix QAlgorithms

set_option maxHeartbeats 1200000
open scoped Matrix Kronecker ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MaximallyEntangledSquashed

open QAlgorithms.Papers.Independent.Intakenext100.P56
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Dependency50.P21 (marginalAB)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J A B C : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C]

/-- A function vanishing at zero commutes with compression along an isometric embedding. -/
private theorem cfc_isometry [DecidableEq I] [DecidableEq J] (W : Matrix J I ℂ) (hW : Wᴴ * W = 1) (H : Matrix I I ℂ)
    (hH : H.IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f (W * H * Wᴴ) = W * cfc f H * Wᴴ := by
  let emb : Matrix I I ℂ →⋆ₙₐ[ℝ] Matrix J J ℂ :=
    { toFun := fun H => W * H * Wᴴ
      map_zero' := by simp
      map_add' := fun x y => by
        change W * (x + y) * Wᴴ = W * x * Wᴴ + W * y * Wᴴ
        rw [Matrix.mul_add, Matrix.add_mul]
      map_mul' := fun x y => by
        change W * (x * y) * Wᴴ = (W * x * Wᴴ) * (W * y * Wᴴ)
        rw [← Matrix.mul_assoc (W * x * Wᴴ) (W * y) Wᴴ,
          ← Matrix.mul_assoc (W * x * Wᴴ) W y,
          Matrix.mul_assoc (W * x) Wᴴ W, hW, Matrix.mul_one, Matrix.mul_assoc W x y]
      map_smul' := fun r x => by
        change W * (r • x) * Wᴴ = r • (W * x * Wᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      map_star' := fun x => by
        change W * xᴴ * Wᴴ = (W * x * Wᴴ)ᴴ
        simp [conjTranspose_mul, Matrix.mul_assoc] }
  have hφ : Continuous emb := by
    change Continuous (fun H : Matrix I I ℂ => W * H * Wᴴ)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hc {K : Type} [Fintype K] (L : Matrix K K ℂ) : ContinuousOn f (quasispectrum ℝ L) := by
    rw [quasispectrum_eq_spectrum_union_zero]
    exact (L.finite_real_spectrum.union (Set.finite_singleton _)).continuousOn f
  have hm := emb.map_cfcₙ f H (hc H) hf hφ hH.isSelfAdjoint (hH.isSelfAdjoint.map emb)
  rw [cfcₙ_eq_cfc (a := H) (hc H) hf, cfcₙ_eq_cfc (a := emb H) (hc (emb H)) hf] at hm
  exact hm.symm

private theorem cfc_scaled_projection [DecidableEq I] [DecidableEq J] (W : Matrix J I ℂ) (hW : Wᴴ * W = 1)
    (r : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f ((r : ℂ) • (W * Wᴴ)) = (f r : ℂ) • (W * Wᴴ) := by
  have he (s : ℝ) : W * (algebraMap ℝ (Matrix I I ℂ) s) * Wᴴ = (s : ℂ) • (W * Wᴴ) := by
    have hsc : algebraMap ℝ (Matrix I I ℂ) s = (s : ℂ) • (1 : Matrix I I ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    rw [hsc]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← he r, cfc_isometry W hW _ (cfc_predicate_algebraMap r) f hf, cfc_algebraMap, he]

private theorem power_scaled_projection [DecidableEq I] [DecidableEq J] (W : Matrix J I ℂ) (hW : Wᴴ * W = 1)
    {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    supportPower ((r : ℂ) • (W * Wᴴ)) t = ((r ^ t : ℝ) : ℂ) • (W * Wᴴ) := by
  unfold supportPower
  rw [cfc_scaled_projection W hW _ _ (by simp)]
  simp [hr]

private def ketColumn (w : I → ℂ) : Matrix I Unit ℂ := fun i _ => w i

omit [Fintype I] in
private theorem ket_outer (w : I → ℂ) : ketColumn w * (ketColumn w)ᴴ =
    pureDensity (WithLp.toLp 2 w) := by
  ext i j
  simp [ketColumn, mul_apply, pureDensity]

private theorem ket_proj (w : I → ℂ) (hw : ∑ i, conj (w i) * w i = 1) :
    (ketColumn w)ᴴ * ketColumn w = 1 := by
  ext ⟨⟩ ⟨⟩
  simpa [ketColumn, mul_apply] using hw

private theorem power_pure [DecidableEq I] (w : I → ℂ)
    (hw : ∑ i, conj (w i) * w i = 1) (a : ℝ) :
    supportPower (pureDensity (WithLp.toLp 2 w)) a = pureDensity (WithLp.toLp 2 w) := by
  rw [← ket_outer w]
  simpa only [Complex.ofReal_one, Real.one_rpow, one_smul] using
    power_scaled_projection (ketColumn w) (ket_proj w hw) (one_ne_zero : (1 : ℝ) ≠ 0) a

omit [Fintype I] in
private theorem scale_outer (r : ℝ) (T : Matrix I J ℂ) :
    ((r : ℂ) • T) * ((r : ℂ) • T)ᴴ = ((r * r : ℝ) : ℂ) • (T * Tᴴ) := by
  rw [Complex.ofReal_mul]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem sqrt_d_coeff (d : ℕ) :
    (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

private theorem v_transpose_isometry {d : ℕ} (V : Matrix B (Fin d) ℂ) (hV : Vᴴ * V = 1) :
    Vᵀ * (Vᵀ)ᴴ = 1 := by
  have ht := congrArg Matrix.transpose hV
  simpa only [transpose_mul, transpose_one, conjTranspose_transpose, transpose_conjTranspose] using ht

/-- The coefficient matrix of the Schmidt ket in the ambient product basis. -/
private def coeff {d : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ) : Matrix A B ℂ :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • (U * Vᵀ)

omit [Fintype A] [Fintype B] in
private theorem ket_coeff {d : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (i : A × B) : maxEntangledKet d U V i = coeff U V i.1 i.2 := by
  simp only [maxEntangledKet, PiLp.toLp_apply, coeff, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, transpose_apply, Complex.ofReal_inv]

omit [Fintype A] in
private theorem coeff_gram {d : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hV : Vᴴ * V = 1) :
    coeff U V * (coeff U V)ᴴ = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (U * Uᴴ) := by
  rw [coeff, scale_outer, sqrt_d_coeff, conjTranspose_mul, ← Matrix.mul_assoc (U * Vᵀ),
    Matrix.mul_assoc U Vᵀ, v_transpose_isometry V hV, Matrix.mul_one]

omit [Fintype A] in
private theorem schmidt_left {d : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hV : Vᴴ * V = 1) :
    traceRight (pureDensity (maxEntangledKet d U V)) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • (U * Uᴴ) := by
  rw [← coeff_gram U V hV]
  ext i j
  simp only [traceRight, Matrix.of_apply, pureDensity, ket_coeff, Matrix.mul_apply,
    conjTranspose_apply, Complex.star_def]

omit [Fintype B] in
private theorem schmidt_right {d : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hU : Uᴴ * U = 1) :
    traceLeft (pureDensity (maxEntangledKet d U V)) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • (V * Vᴴ) := by
  rw [← schmidt_left V U hU]
  have hs (i : A) (j : B) : maxEntangledKet d U V (i,j) = maxEntangledKet d V U (j,i) := by
    simp only [maxEntangledKet, PiLp.toLp_apply, mul_comm (U i _) (V j _)]
  ext i j
  simp only [traceLeft, traceRight, Matrix.of_apply, pureDensity, hs]

private theorem projection_trace {d : ℕ} (W : Matrix I (Fin d) ℂ) (hW : Wᴴ * W = 1) :
    (W * Wᴴ).trace = (d : ℂ) := by
  rw [trace_mul_comm, hW, trace_one, Fintype.card_fin]

private theorem trace_traceLeft (P : Matrix (I × J) (I × J) ℂ) : (traceLeft P).trace = P.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem schmidt_norm {d : ℕ} (hd : 0 < d) (U : Matrix A (Fin d) ℂ)
    (V : Matrix B (Fin d) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ∑ i, conj (maxEntangledKet d U V i) * maxEntangledKet d U V i = 1 := by
  rw [show (∑ i, conj (maxEntangledKet d U V i) * maxEntangledKet d U V i) =
      (pureDensity (maxEntangledKet d U V)).trace by
    simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, mul_comm (conj _)]]
  rw [← trace_traceLeft, schmidt_right U V hU, trace_smul, projection_trace V hV]
  change ((↑((d : ℝ)⁻¹) : ℂ) * (d : ℂ)) = 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

private theorem schmidt_project {d : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hU : Uᴴ * U = 1) :
    ((U * Uᴴ) ⊗ₖ (1 : Matrix B B ℂ)) * ketColumn (fun i => maxEntangledKet d U V i) =
      ketColumn (fun i => maxEntangledKet d U V i) := by
  have hmul : (U * Uᴴ) * coeff U V = coeff U V := by
    rw [coeff, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc U, hU, Matrix.mul_one]
  ext ⟨i,j⟩ u
  have hsum : (((U * Uᴴ) ⊗ₖ (1 : Matrix B B ℂ)) *
      ketColumn (fun k => maxEntangledKet d U V k)) (i,j) u = ((U * Uᴴ) * coeff U V) i j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, ketColumn, ket_coeff,
      Matrix.one_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hsum, hmul]
  exact (ket_coeff U V (i,j)).symm

private theorem traceRight_kron_mul (Q : Matrix I I ℂ) (M : Matrix (I × J) (I × J) ℂ) :
    traceRight ((Q ⊗ₖ (1 : Matrix J J ℂ)) * M) = Q * traceRight M := by
  ext i j
  simp only [traceRight, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_comm

private theorem trace_traceRight (M : Matrix (I × J) (I × J) ℂ) : (traceRight M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, traceRight, Fintype.sum_prod_type]

/-- A positive extension of a rank-one projection is supported on its range tensored
with the entire auxiliary space. Compression to that range gives the auxiliary state. -/
private theorem pure_extension (w : I → ℂ) (hw : ∑ i, conj (w i) * w i = 1)
    (M : Matrix (I × J) (I × J) ℂ) (hM : IsDensityMatrix M)
    (hMarg : traceRight M = ketColumn w * (ketColumn w)ᴴ) :
    ∃ S : Matrix J J ℂ, IsDensityMatrix S ∧ M = (ketColumn w * (ketColumn w)ᴴ) ⊗ₖ S := by
  let P := ketColumn w * (ketColumn w)ᴴ
  have hP : P.IsHermitian := isHermitian_mul_conjTranspose_self _
  have hPP : P * P = P := by
    change _ = ketColumn w * (ketColumn w)ᴴ
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc (ketColumn w)ᴴ, ket_proj w hw, Matrix.one_mul]
  let K := (1 - P) ⊗ₖ (1 : Matrix J J ℂ)
  have hK₁ : K = 1 - P ⊗ₖ (1 : Matrix J J ℂ) := by
    ext ⟨i,c⟩ ⟨j,e⟩
    rw [← one_kronecker_one]
    change ((1 : Matrix I I ℂ) i j - P i j) * (1 : Matrix J J ℂ) c e = _
    exact sub_mul _ _ _
  have hK₂ : Kᴴ = K := by
    change (kroneckerMap (· * ·) (1 - P) (1 : Matrix J J ℂ))ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one, conjTranspose_one, hP.eq]
  have hK₃ : K * K = K := by
    change ((1 - P) ⊗ₖ (1 : Matrix J J ℂ)) * ((1 - P) ⊗ₖ (1 : Matrix J J ℂ)) = _
    rw [← mul_kronecker_mul, Matrix.one_mul, sub_mul, Matrix.one_mul, mul_sub,
      Matrix.mul_one, hPP, sub_self, sub_zero]
  have hT : (K * M * K).trace = 0 := by
    rw [trace_mul_cycle, hK₃, ← trace_traceRight (K * M), traceRight_kron_mul, hMarg]
    change ((1 - P) * P).trace = 0
    rw [sub_mul, Matrix.one_mul, hPP, sub_self, trace_zero]
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.1.nonneg
  change M = Yᴴ * Y at hY
  have hYK : Y * K = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, hK₂, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, ← hY,
      ← Matrix.mul_assoc]
    have hPos := hM.1.conjTranspose_mul_mul_same K
    rw [hK₂] at hPos
    exact hPos.trace_eq_zero_iff.mp hT
  have hMK : M * K = 0 := by rw [hY, Matrix.mul_assoc, hYK, Matrix.mul_zero]
  have hKM : K * M = 0 := by
    simpa only [conjTranspose_mul, hK₂, hM.1.isHermitian.eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hMK
  let T : Matrix (I × J) J ℂ := fun i c => w i.1 * (1 : Matrix J J ℂ) i.2 c
  have hTt (R : Matrix J J ℂ) : T * R * Tᴴ = P ⊗ₖ R := by
    ext ⟨i,c⟩ ⟨j,e⟩
    have hLeft (k : J) : (T * R) (i,c) k = w i * R c k := by
      change (∑ q, (w i * (1 : Matrix J J ℂ) c q) * R q k) = _
      simp [Matrix.one_apply, mul_ite, ite_mul, Finset.sum_ite_eq]
    have hRight (k : J) : Tᴴ k (j,e) = if e = k then conj (w j) else 0 := by
      change conj (w j * (1 : Matrix J J ℂ) e k) = _
      by_cases h : e = k <;> simp [Matrix.one_apply, h]
    rw [Matrix.mul_apply]
    simp only [hLeft, hRight, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, kronecker_apply, P, Matrix.mul_apply, ketColumn,
      conjTranspose_apply, Complex.star_def, Fintype.sum_unique]
    ring
  have hTT : T * Tᴴ = P ⊗ₖ (1 : Matrix J J ℂ) := by simpa using hTt 1
  have hsupport : P ⊗ₖ (1 : Matrix J J ℂ) = 1 - K := by rw [hK₁, sub_sub_cancel]
  let S := Tᴴ * M * T
  have he : M = P ⊗ₖ S := by
    rw [← hTt S]
    have hassoc : T * S * Tᴴ = (T * Tᴴ) * M * (T * Tᴴ) := by
      simp only [S, Matrix.mul_assoc]
    rw [hassoc, hTT, hsupport, sub_mul, Matrix.one_mul, hKM, sub_zero, mul_sub,
      Matrix.mul_one, hMK, sub_zero]
  have hPtr : P.trace = 1 := by rw [trace_mul_comm, ket_proj w hw]; simp
  have hStr : S.trace = 1 := by
    have h := hM.2
    rw [he, trace_kronecker, hPtr, one_mul] at h
    exact h
  exact ⟨S, ⟨hM.1.conjTranspose_mul_mul_same T, hStr⟩, he⟩

private lemma cfc_real_diagonal {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  let A := diagonal (fun i => (d i : ℂ))
  have hA : IsSelfAdjoint A := by
    change (diagonal fun i => (d i : ℂ)).IsHermitian
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal _
  have hspec : spectrum ℝ A = Set.range d := by
    ext x
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
    simp [Complex.ofReal_inj]
  let p := Lagrange.interpolate (Finset.univ.image d) id f
  have hp (i : I) : p.eval (d i) = f (d i) :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (by simp)
  have h₁ : cfc f A = Polynomial.aeval A p := by
    rw [← cfc_polynomial p A hA]
    apply cfc_congr
    rw [hspec]
    rintro _ ⟨i, rfl⟩
    exact (hp i).symm
  change cfc f A = _
  rw [h₁]
  change Polynomial.aeval (Matrix.diagonalAlgHom ℝ (fun i => (d i : ℂ))) p = _
  rw [Polynomial.aeval_algHom_apply]
  apply congrArg Matrix.diagonal
  funext i
  change Pi.evalAlgHom ℝ (fun _ : I => ℂ) i (Polynomial.aeval (fun i => (d i : ℂ)) p) = _
  rw [← Polynomial.aeval_algHom_apply]
  change Polynomial.aeval ((d i : ℝ) : ℂ) p = _
  have hcast := (Polynomial.ofReal_eval (K := ℂ) p (d i)).symm
  change Polynomial.aeval ((d i : ℝ) : ℂ) p = ((p.eval (d i) : ℝ) : ℂ) at hcast
  rw [hcast, hp]

private lemma cfc_unitary {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) = (U : Matrix I I ℂ) * cfc f A * (U : Matrix I I ℂ)ᴴ := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have hφ : Continuous φ := φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hf : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  exact (StarAlgHomClass.map_cfc φ f A hf hφ hA.isSelfAdjoint (hA.isSelfAdjoint.map φ)).symm

private lemma supportPower_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix I I ℂ} {B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (t : ℝ) : supportPower (A ⊗ₖ B) t = supportPower A t ⊗ₖ supportPower B t := by
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  let x := hA.1.eigenvalues
  let y := hB.1.eigenvalues
  let U := hA.1.eigenvectorUnitary
  let V := hB.1.eigenvectorUnitary
  let W : Matrix.unitaryGroup (I × J) ℂ := ⟨(U : Matrix I I ℂ) ⊗ₖ (V : Matrix J J ℂ),
    Matrix.kronecker_mem_unitary U.property V.property⟩
  let z : I × J → ℝ := fun ij => x ij.1 * y ij.2
  have hD : (diagonal (fun ij => (z ij : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal _
  have hDiag (a : I → ℝ) (b : J → ℝ) :
      (diagonal fun i => (a i : ℂ)) ⊗ₖ (diagonal fun j => (b j : ℂ)) =
      diagonal (fun ij : I × J => ((a ij.1 * b ij.2 : ℝ) : ℂ)) := by
    simp [Matrix.diagonal_kronecker_diagonal]
  have hP : A ⊗ₖ B = (W : Matrix (I × J) (I × J) ℂ) * diagonal (fun ij => (z ij : ℂ)) * (W : Matrix (I × J) (I × J) ℂ)ᴴ := by
    rw [hA.1.spectral_theorem, hB.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W, conjTranspose_kronecker,
      mul_kronecker_mul]
    change ((U : Matrix I I ℂ) ⊗ₖ (V : Matrix J J ℂ)) *
        ((diagonal fun i => (x i : ℂ)) ⊗ₖ (diagonal fun j => (y j : ℂ))) *
        ((U : Matrix I I ℂ)ᴴ ⊗ₖ (V : Matrix J J ℂ)ᴴ) = _
    rw [hDiag x y]
  change cfc f (A ⊗ₖ B) = cfc f A ⊗ₖ cfc f B
  rw [hP, cfc_unitary W _ hD, cfc_real_diagonal, hA.1.cfc_eq, hB.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W,
    conjTranspose_kronecker, mul_kronecker_mul]
  congr 2
  change (diagonal fun i => (f (z i) : ℂ)) =
    (diagonal fun i => (f (x i) : ℂ)) ⊗ₖ (diagonal fun j => (f (y j) : ℂ))
  rw [hDiag]
  congr 1
  funext ij
  change (f (x ij.1 * y ij.2) : ℂ) = (f (x ij.1) * f (y ij.2) : ℝ)
  rcases eq_or_ne (x ij.1) 0 with hx | hx
  · simp [f, hx]
  rcases eq_or_ne (y ij.2) 0 with hy | hy
  · simp [f, hy]
  simp only [f, hx, hy, mul_ne_zero hx hy, if_false, Complex.ofReal_inj]
  exact Real.mul_rpow (hA.eigenvalues_nonneg _) (hB.eigenvalues_nonneg _)

private theorem supportPower_one (M : Matrix I I ℂ) (hM : M.IsHermitian) :
    supportPower M 1 = M := by
  unfold supportPower
  conv_rhs => rw [← cfc_id' ℝ M hM.isSelfAdjoint]
  apply cfc_congr
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

private theorem supportPower_mul (M : Matrix I I ℂ) (hM : M.PosSemidef) (s t : ℝ) :
    supportPower M s * supportPower M t = supportPower M (s + t) := by
  unfold supportPower
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
    M.finite_real_spectrum.continuousOn _
  rw [← cfc_mul _ _ _ (hcont _) (hcont _)]
  apply cfc_congr
  intro x hx
  have hnonneg : 0 ≤ x := by
    obtain ⟨i, rfl⟩ := hM.1.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hM.eigenvalues_nonneg i
  rcases hnonneg.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · simp only [hpos.ne', if_false]
    exact (Real.rpow_add hpos s t).symm

private theorem supportPower_inverse_order (M : Matrix I I ℂ) (hM : M.PosSemidef)
    {a : ℝ} (ha : 0 < a) : supportPower (supportPower M a) (1/a) = M := by
  let f (t x : ℝ) := if x = 0 then 0 else x ^ t
  have hs := M.finite_real_spectrum
  change cfc (f (1/a)) (cfc (f a) M) = _
  rw [← cfc_comp (f (1/a)) (f a) M hM.1.isSelfAdjoint
    (hs.image _ |>.continuousOn _) (hs.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℝ M hM.1.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  have hnonneg : 0 ≤ x := by
    obtain ⟨i, rfl⟩ := hM.1.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hM.eigenvalues_nonneg i
  rcases hnonneg.eq_or_lt with hzero | hpos
  · simp [← hzero, f]
  · simp only [Function.comp_apply, f, hpos.ne', (Real.rpow_pos_of_pos hpos a).ne', if_false]
    rw [← Real.rpow_mul hpos.le, mul_one_div_cancel ha.ne', Real.rpow_one]

private def assocStar (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :
    Matrix ((A × B) × C) ((A × B) × C) ℂ ≃⋆ₐ[ℂ]
      Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc A B C)) (fun _ => rfl)

private def tensor3 (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ := assocStar A B C (P ⊗ₖ S)

private theorem tensor3_apply (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ)
    (i j : A × (B × C)) : tensor3 P S i j = P (i.1,i.2.1) (j.1,j.2.1) * S i.2.2 j.2.2 := rfl

private theorem tensor3_mul (P Q : Matrix (A × B) (A × B) ℂ) (S T : Matrix C C ℂ) :
    tensor3 P S * tensor3 Q T = tensor3 (P * Q) (S * T) := by
  simp only [tensor3, mul_kronecker_mul, map_mul]

private theorem tensor3_marginal (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ) :
    marginalAB (tensor3 P S) = S.trace • P := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [marginalAB, tensor3_apply, Matrix.smul_apply, smul_eq_mul, trace, diag, ← Finset.mul_sum]
  exact mul_comm _ _

private theorem tensor3_marginalAC (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ) :
    marginalAC (tensor3 P S) = traceRight P ⊗ₖ S := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (∑ b : B, P (i,b) (k,b) * S j l) = (∑ b : B, P (i,b) (k,b)) * S j l
  exact (Finset.sum_mul ..).symm

private theorem tensor3_traceLeft (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ) :
    traceLeft (tensor3 P S) = traceLeft P ⊗ₖ S := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (∑ a : A, P (a,i) (a,k) * S j l) = (∑ a : A, P (a,i) (a,k)) * S j l
  exact (Finset.sum_mul ..).symm

omit [Fintype J] in
private theorem traceLeft_kronecker (P : Matrix I I ℂ) (S : Matrix J J ℂ) :
    traceLeft (P ⊗ₖ S) = P.trace • S := by
  ext i j
  change (∑ k : I, P k k * S i j) = (∑ k : I, P k k) * S i j
  exact (Finset.sum_mul ..).symm

private theorem trace_reindex_square (e : I ≃ J) (M : Matrix I I ℂ) :
    (M.submatrix e.symm e.symm).trace = M.trace :=
  e.symm.sum_comp (fun i => M i i)

private theorem tensor3_density (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ)
    (hP : IsDensityMatrix P) (hS : IsDensityMatrix S) : IsDensityMatrix (tensor3 P S) := by
  refine ⟨(hP.1.kronecker hS.1).submatrix (Equiv.prodAssoc A B C).symm, ?_⟩
  change ((P ⊗ₖ S).submatrix (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm).trace = 1
  rw [trace_reindex_square, trace_kronecker, hP.2, hS.2, mul_one]

private theorem tensor3_factor (w : A × B → ℂ) (hw : ∑ i, conj (w i) * w i = 1)
    (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hM : IsDensityMatrix M)
    (hMarg : marginalAB M = ketColumn w * (ketColumn w)ᴴ) :
    ∃ S : Matrix C C ℂ, IsDensityMatrix S ∧ M = tensor3 (ketColumn w * (ketColumn w)ᴴ) S := by
  let e := Equiv.prodAssoc A B C
  let N := M.submatrix e e
  have hN : IsDensityMatrix N := ⟨hM.1.submatrix e, (trace_reindex_square e.symm M).trans hM.2⟩
  obtain ⟨S, hS, he⟩ := pure_extension w hw N hN hMarg
  exact ⟨S, hS, congrArg (assocStar A B C) he⟩

private theorem tensor3_power (P : Matrix (A × B) (A × B) ℂ) (S : Matrix C C ℂ)
    (hP : P.PosSemidef) (hS : S.PosSemidef) (t : ℝ) :
    supportPower (tensor3 P S) t = tensor3 (supportPower P t) (supportPower S t) := by
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  let e := assocStar A B C
  have h := (hP.kronecker hS).1.isSelfAdjoint
  have hcont : Continuous e :=
    e.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  change cfc f (e (P ⊗ₖ S)) = e (supportPower P t ⊗ₖ supportPower S t)
  rw [← supportPower_kronecker hP hS t]
  exact (StarAlgHomClass.map_cfc e f (P ⊗ₖ S)
    ((P ⊗ₖ S).finite_real_spectrum.continuousOn _) hcont h (h.map e)).symm

private theorem embedAC_kronecker (P : Matrix A A ℂ) (S : Matrix C C ℂ) :
    embedAC (B := B) (P ⊗ₖ S) = tensor3 (P ⊗ₖ (1 : Matrix B B ℂ)) S := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  by_cases h : j = m <;> simp [embedAC, tensor3_apply, h]
private theorem scaled_gram_psd (W : Matrix I J ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (W * Wᴴ)).PosSemidef :=
  (posSemidef_self_mul_conjTranspose W).smul (Complex.nonneg_iff.mpr ⟨hr, rfl⟩)

/-- The ancilla powers combine to exponent one in the partial trace and to
exponent `a` after both factors from the conditioning register. -/
private theorem product_cmi {d : ℕ} (hd : 0 < d) (U : Matrix A (Fin d) ℂ)
    (V : Matrix B (Fin d) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (S : Matrix C C ℂ) (hS : IsDensityMatrix S) :
    renyiCMI a (tensor3 (pureDensity (maxEntangledKet d U V)) S) = 2 * Real.log d := by
  let r := (d : ℝ)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let w : A × B → ℂ := fun i => maxEntangledKet d U V i
  let P := pureDensity (maxEntangledKet d U V)
  let PA := U * Uᴴ
  let PB := V * Vᴴ
  let T := PA ⊗ₖ (1 : Matrix B B ℂ)
  let s := (1-a)/2
  let t := (a-1)/2
  have hw := schmidt_norm hd U V hU hV
  have hPdef : P = ketColumn w * (ketColumn w)ᴴ := (ket_outer w).symm
  have hP : P.PosSemidef := hPdef ▸ posSemidef_self_mul_conjTranspose (ketColumn w)
  have hTP : T * P = P := by
    rw [hPdef, ← Matrix.mul_assoc, schmidt_project U V hU]
  have hTH : Tᴴ = T := by
    change (kroneckerMap (· * ·) PA (1 : Matrix B B ℂ))ᴴ = _
    rw [conjTranspose_kronecker, (isHermitian_mul_conjTranspose_self U).eq, conjTranspose_one]
  have hPT : P * T = P := by
    simpa only [conjTranspose_mul, hTH, hP.1.eq] using congrArg Matrix.conjTranspose hTP
  have hR : embedAC (B := B) (supportPower (marginalAC (tensor3 P S)) s) =
      tensor3 (((r ^ s : ℝ) : ℂ) • T) (supportPower S s) := by
    rw [tensor3_marginalAC, schmidt_left U V hV,
      supportPower_kronecker (scaled_gram_psd U hr.le) hS.1,
      power_scaled_projection U hU hr.ne', embedAC_kronecker, smul_kronecker]
  have hC : traceLeft (traceLeft (tensor3 P S)) = S := by
    rw [tensor3_traceLeft, traceLeft_kronecker, trace_traceLeft, hPdef,
      trace_mul_comm, ket_proj w hw, trace_one]
    simp
  have hPow : supportPower (tensor3 P S) a = tensor3 P (supportPower S a) := by
    rw [tensor3_power P S hP hS.1]
    congr 1
    exact power_pure w hw a
  have hInner : ((r ^ s : ℝ) : ℂ) • T * P * (((r ^ s : ℝ) : ℂ) • T) =
      ((r ^ (1-a) : ℝ) : ℂ) • P := by
    rw [Matrix.smul_mul, hTP, Matrix.smul_mul, Matrix.mul_smul, hPT, smul_smul,
      ← Complex.ofReal_mul, ← Real.rpow_add hr]
    congr 3
    dsimp [s]
    ring
  have hMarg : traceLeft (((r ^ (1-a) : ℝ) : ℂ) • P) =
      ((r ^ (2-a) : ℝ) : ℂ) • PB := by
    have hcomm (z : ℂ) : traceLeft (z • P) = z • traceLeft P := by
      ext i j
      exact (Finset.mul_sum ..).symm
    rw [hcomm, schmidt_right U V hU, smul_smul, ← Complex.ofReal_mul]
    change ((↑(r ^ (1-a) * r) : ℂ) • PB) = _
    have he : r ^ (1-a) * r = r ^ (2-a) := by
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1
      ring
    rw [he]
  have hInnerS : supportPower S s * supportPower S a * supportPower S s = S := by
    rw [supportPower_mul S hS.1, supportPower_mul S hS.1,
      show s + a + s = 1 by dsimp [s]; ring, supportPower_one S hS.1.1]
  have hOuterS : supportPower S t * S * supportPower S t = supportPower S a := by
    calc
      _ = supportPower S t * supportPower S 1 * supportPower S t := by rw [supportPower_one S hS.1.1]
      _ = _ := by
        rw [supportPower_mul S hS.1, supportPower_mul S hS.1]
        congr 1
        dsimp [t]
        ring
  unfold renyiCMI
  rw [if_neg ha₁]
  dsimp only
  rw [hC, hR, hPow, tensor3_mul, tensor3_mul, hInner, hInnerS, tensor3_traceLeft, hMarg]
  change a / (a-1) * Real.log (supportPower
    (((1 : Matrix B B ℂ) ⊗ₖ supportPower S t) *
      ((((r ^ (2-a) : ℝ) : ℂ) • PB) ⊗ₖ S) *
      ((1 : Matrix B B ℂ) ⊗ₖ supportPower S t)) (1/a)).trace.re = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hOuterS]
  have hPowerS : (supportPower S a).PosSemidef := by
    unfold supportPower
    apply Matrix.nonneg_iff_posSemidef.mp
    apply cfc_nonneg
    intro x _
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (by
        rename_i hx
        obtain ⟨i, rfl⟩ := hS.1.1.spectrum_real_eq_range_eigenvalues ▸ ‹x ∈ spectrum ℝ S›
        exact hS.1.eigenvalues_nonneg i) _
  rw [supportPower_kronecker (scaled_gram_psd V (Real.rpow_nonneg hr.le _)) hPowerS,
    supportPower_inverse_order S hS.1 ha, trace_kronecker, hS.2, mul_one,
    power_scaled_projection V hV (Real.rpow_pos_of_pos hr _).ne', trace_smul,
    projection_trace V hV, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← Real.rpow_mul hr.le]
  have hlog : Real.log (r ^ ((2-a) * (1/a)) * (d : ℝ)) = (2 * (a-1)/a) * Real.log d := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [Real.log_mul (Real.rpow_pos_of_pos hr _).ne' hd'.ne', Real.log_rpow hr,
      show Real.log r = -Real.log (d : ℝ) by exact Real.log_inv _]
    field_simp [ha.ne']
    ring
  rw [hlog]
  field_simp [ha.ne', sub_ne_zero.mpr ha₁]

private theorem squashed_value {d : ℕ} (hd : 0 < d) (U : Matrix A (Fin d) ℂ)
    (V : Matrix B (Fin d) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (a : ℝ) (ha : DPOrder a) :
    renyiSquashed a (pureDensity (maxEntangledKet d U V)) = (Real.log d : EReal) := by
  let w : A × B → ℂ := fun i => maxEntangledKet d U V i
  let P := pureDensity (maxEntangledKet d U V)
  have hw := schmidt_norm hd U V hU hV
  have hPdef : ketColumn w * (ketColumn w)ᴴ = P := ket_outer w
  have hP : IsDensityMatrix P := by
    rw [← hPdef]
    refine ⟨posSemidef_self_mul_conjTranspose _, ?_⟩
    rw [trace_mul_comm, ket_proj w hw, trace_one]
    simp
  have hconstant (e : ℕ) (M : Matrix (A × (B × Fin (e+1))) (A × (B × Fin (e+1))) ℂ)
      (hM : IsDensityMatrix M) (hMarg : marginalAB M = P) : renyiCMI a M = 2 * Real.log d := by
    obtain ⟨S, hS, hEq⟩ := tensor3_factor w hw M hM (hMarg.trans hPdef.symm)
    rw [hEq, hPdef]
    exact product_cmi hd U V hU hV ha.1.1 ha.1.2 S hS
  let S : Matrix (Fin (0+1)) (Fin (0+1)) ℂ := 1
  have hS : IsDensityMatrix S := ⟨Matrix.PosSemidef.one, by simp [S, trace_one]⟩
  have hSP : marginalAB (tensor3 P S) = P := by rw [tensor3_marginal, hS.2, one_smul]
  unfold renyiSquashed
  have hinf : sInf {v : EReal | ∃ e : ℕ,
      ∃ M : Matrix (A × (B × Fin (e+1))) (A × (B × Fin (e+1))) ℂ,
        IsDensityMatrix M ∧ marginalAB M = P ∧ v = (renyiCMI a M : EReal)} =
      ((2 * Real.log d : ℝ) : EReal) := by
    apply le_antisymm
    · exact sInf_le ⟨0, tensor3 P S, tensor3_density P S hP hS, hSP,
        congrArg (fun x : ℝ => (x : EReal)) (hconstant 0 _ (tensor3_density P S hP hS) hSP).symm⟩
    · apply le_sInf
      rintro _ ⟨e, M, hM, hMarg, rfl⟩
      rw [hconstant e M hM hMarg]
  change (1/2 : EReal) * _ = _
  rw [hinf]
  have hhalf : (1/2 : EReal) = (((1/2 : ℝ)) : EReal) := by
    rw [EReal.coe_div, EReal.coe_one]
    rfl
  rw [hhalf, ← EReal.coe_mul]
  congr 1
  ring

end MaximallyEntangledSquashed

open QAlgorithms.Papers.Independent.Intakenext100.P56
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Rényi squashed entanglement of a maximally entangled state of Schmidt rank `d`. -/
theorem solution {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : ℝ) (ha : DPOrder a)
    (d : ℕ) (hd : 0 < d) (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    renyiSquashed a (pureDensity (maxEntangledKet d U V)) = (Real.log d : EReal) := by
  exact MaximallyEntangledSquashed.squashed_value hd U V hU hV a ha
