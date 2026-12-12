-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P56.maximally_entangled_discord
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:03:26.800524+00:00
-- url     : https://prove2.me/submissions/28777dac-cd2e-4f1c-a1ad-505bc535a925

import Definitions.hex_88.hex_a3.Def_QAlgorithms_Papers_Independent_Intakenext100_P56

noncomputable section

open Matrix QAlgorithms

set_option maxHeartbeats 1200000
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MaximallyEntangledDiscord

open QAlgorithms.Papers.Independent.Intakenext100.P56
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J X A B : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A] [Fintype B]

private theorem cfc_spectral [DecidableEq I] (H : Matrix I I ℂ) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H = (hH.eigenvectorUnitary : Matrix I I ℂ) *
      diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
  rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private theorem cfc_diag_real [DecidableEq I] (r : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (r i : ℂ)) = diagonal fun i => (f (r i) : ℂ) := by
  let emb : (I → ℂ) →⋆ₐ[ℝ] Matrix I I ℂ :=
    { toFun := diagonal
      map_zero' := diagonal_zero
      map_one' := rfl
      map_add' := fun a b => (diagonal_add a b).symm
      map_mul' := fun a b => (diagonal_mul_diagonal a b).symm
      commutes' := fun _ => rfl
      map_star' := fun a => (diagonal_conjTranspose a).symm }
  let D := diagonal (fun i => (r i : ℂ))
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ <|
    funext fun i => by simp
  have hs : spectrum ℝ D ⊆ Set.range r := by
    intro x hx
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Complex.ofReal_injective hi⟩
  let s := Finset.univ.image r
  let p := Lagrange.interpolate s id f
  have hp (x : ℝ) (hx : x ∈ Set.range r) : p.eval x = f x := by
    exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) (by simpa [s] using hx)
  have he : cfc f D = cfc p.eval D := cfc_congr (fun x hx => (hp x (hs hx)).symm)
  rw [he, cfc_polynomial p D hD.isSelfAdjoint]
  change Polynomial.aeval (emb (fun i => (r i : ℂ))) p = _
  rw [Polynomial.aeval_algHom_apply emb]
  ext i j
  change diagonal (Polynomial.aeval (fun i => (r i : ℂ)) p) i j = _
  have hh : (Polynomial.aeval (fun i => (r i : ℂ)) p : I → ℂ) = fun i => (f (r i) : ℂ) := by
    funext i
    change (Pi.evalAlgHom ℝ (fun _ : I => ℂ) i) (Polynomial.aeval (fun i => (r i : ℂ)) p) = _
    rw [← Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : I => ℂ) i)]
    change Polynomial.aeval (algebraMap ℝ ℂ (r i)) p = _
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hp _ ⟨i, rfl⟩]
    rfl
  rw [hh]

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

private theorem cfc_block [DecidableEq I] [DecidableEq X] (K : X → Matrix I I ℂ) (hK : ∀ x, (K x).IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f (blockDiagonal K) = blockDiagonal (fun x => cfc f (K x)) := by
  let U : X → Matrix I I ℂ := fun x => (hK x).eigenvectorUnitary
  let D : X → Matrix I I ℂ := fun x => diagonal (fun i => (hK x |>.eigenvalues i : ℂ))
  have hUD : ∀ x, K x = U x * D x * (U x)ᴴ := by
    intro x
    conv_lhs => rw [(hK x).spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hU : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one (m := I) (o := X)]
    congr 1
    funext x
    exact Unitary.coe_star_mul_self (hK x).eigenvectorUnitary
  have hK' : blockDiagonal K = blockDiagonal U * blockDiagonal D * (blockDiagonal U)ᴴ := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    congr 1
    exact funext hUD
  have hD : blockDiagonal D = diagonal (fun ix : I × X => ((hK ix.2).eigenvalues ix.1 : ℂ)) :=
    blockDiagonal_diagonal _
  have hDh : (blockDiagonal D).IsHermitian := by
    rw [hD]
    apply isHermitian_diagonal_of_self_adjoint
    funext i
    simp
  rw [hK', cfc_isometry (blockDiagonal U) hU (blockDiagonal D) hDh f hf, hD,
    cfc_diag_real]
  have hDf := blockDiagonal_diagonal (fun x i => (f ((hK x).eigenvalues i) : ℂ))
  rw [← hDf, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext x
  exact (cfc_spectral _ (hK x) f).symm

private theorem cfc_scaled_projection [DecidableEq I] [DecidableEq J] (W : Matrix J I ℂ) (hW : Wᴴ * W = 1)
    (r : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f ((r : ℂ) • (W * Wᴴ)) = (f r : ℂ) • (W * Wᴴ) := by
  have he (s : ℝ) : W * (algebraMap ℝ (Matrix I I ℂ) s) * Wᴴ = (s : ℂ) • (W * Wᴴ) := by
    have hsc : algebraMap ℝ (Matrix I I ℂ) s = (s : ℂ) • (1 : Matrix I I ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, h]
    rw [hsc]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← he r, cfc_isometry W hW _ (cfc_predicate_algebraMap r) f hf, cfc_algebraMap, he]

private theorem power_scaled_projection [DecidableEq I] [DecidableEq J] (W : Matrix J I ℂ) (hW : Wᴴ * W = 1)
    {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    supportPower ((r : ℂ) • (W * Wᴴ)) t = ((r ^ t : ℝ) : ℂ) • (W * Wᴴ) := by
  unfold supportPower
  rw [cfc_scaled_projection W hW _ _ (by simp)]
  simp [hr]

private theorem sqrt_psd (H : Matrix I I ℂ) (hH : H.PosSemidef) :
    (cfc Real.sqrt H).IsHermitian ∧ cfc Real.sqrt H * cfc Real.sqrt H = H := by
  have hc : ContinuousOn Real.sqrt (spectrum ℝ H) := Real.continuous_sqrt.continuousOn
  refine ⟨cfc_predicate _ _, ?_⟩
  rw [← cfc_mul _ _ _ hc hc]
  conv_rhs => rw [← cfc_id' ℝ H hH.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro r hr
  obtain ⟨i, rfl⟩ := hH.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hr
  exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)

/-- The Gram matrix of a flattened matrix is its squared Hilbert–Schmidt norm. -/
private theorem flatten_gram {K : Type} [Fintype K] (T : Matrix I J ℂ)
    (e : K ≃ I × J) :
    (∑ k : K, conj (T (e k).1 (e k).2) * T (e k).1 (e k).2) = (Tᴴ * T).trace := by
  change (∑ k, (fun ij : I × J => conj (T ij.1 ij.2) * T ij.1 ij.2) (e k)) = _
  calc
    _ = ∑ ij : I × J, conj (T ij.1 ij.2) * T ij.1 ij.2 :=
      e.sum_comp (fun ij : I × J => conj (T ij.1 ij.2) * T ij.1 ij.2)
    _ = _ := by
      simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
      exact Finset.sum_comm

private def ketColumn (w : I → ℂ) : Matrix I Unit ℂ := fun i _ => w i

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

private theorem scale_outer (r : ℝ) (T : Matrix I J ℂ) :
    ((r : ℂ) • T) * ((r : ℂ) • T)ᴴ = ((r * r : ℝ) : ℂ) • (T * Tᴴ) := by
  rw [Complex.ofReal_mul]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem bx_block {m : ℕ} (T : Fin m → Matrix A B ℂ) (w : ((Fin m × A) × (B × Fin m)) → ℂ)
    (hw : ∀ x i j y, w ((x,i),(j,y)) = if x = y then T x i j else 0) :
    traceLeft (pureDensity (WithLp.toLp 2 w)) =
      blockDiagonal (fun x => ((T x)ᴴ * T x)ᵀ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  change ∑ e : Fin m × A, w (e,(i,x)) * conj (w (e,(j,y))) = _
  simp only [Fintype.sum_prod_type, hw, blockDiagonal_apply, transpose_apply, mul_apply,
    conjTranspose_apply]
  by_cases h : x = y
  · subst y
    simp only [ite_true]
    rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · intro l _ hl
      simp [hl]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l = x
    · subst l
      simp [h]
    · simp [hl]

private theorem x_block {m : ℕ} (K : Fin m → Matrix B B ℂ) :
    traceLeft (blockDiagonal K) = diagonal (fun x => (K x).trace) := by
  ext x y
  by_cases h : x = y <;> simp [traceLeft, blockDiagonal_apply, Matrix.trace, diagonal_apply, h]

private theorem sandwich_ket (R : Matrix I I ℂ) (hR : R.IsHermitian) (w : I → ℂ) :
    R * pureDensity (WithLp.toLp 2 w) * R =
      pureDensity (WithLp.toLp 2 (R *ᵥ w)) := by
  have hc : R * ketColumn w = ketColumn (R *ᵥ w) := by
    ext i ⟨⟩
    rfl
  rw [← ket_outer, ← ket_outer, ← hc, conjTranspose_mul, hR.eq]
  simp only [Matrix.mul_assoc]

private theorem embed_hermitian {m : ℕ} (H : Matrix ((Fin m × A) × Fin m) ((Fin m × A) × Fin m) ℂ)
    (hH : H.IsHermitian) : (embedAC (B := B) H).IsHermitian := by
  ext ⟨e,b,x⟩ ⟨e',b',x'⟩
  by_cases hb : b = b'
  · subst b'
    simpa [conjTranspose_apply, embedAC] using congr_fun (congr_fun hH.eq (e,x)) (e',x')
  · simp [embedAC, conjTranspose_apply, hb, Ne.symm hb]

private theorem dia_sandwich (g : X → ℝ) (K : X → Matrix B B ℂ) :
    Matrix.kronecker (1 : Matrix B B ℂ) (diagonal (fun x => (g x : ℂ))) *
      blockDiagonal K * Matrix.kronecker (1 : Matrix B B ℂ) (diagonal (fun x => (g x : ℂ))) =
    blockDiagonal (fun x => ((g x * g x : ℝ) : ℂ) • K x) := by
  have he : Matrix.kronecker (1 : Matrix B B ℂ) (diagonal (fun x => (g x : ℂ))) =
      blockDiagonal (fun x => (g x : ℂ) • (1 : Matrix B B ℂ)) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : x = y <;> simp [Matrix.kronecker_apply, Matrix.blockDiagonal_apply,
      diagonal_apply, h, mul_comm]
  rw [he, ← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext x
  rw [Complex.ofReal_mul]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]

private theorem sqrt_d_coeff (d : ℕ) :
    (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

private theorem measurement_ket {d m : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (M : Fin m → Matrix A A ℂ) :
    let L := (↑((Real.sqrt (d : ℝ))⁻¹) : ℂ) • (U * Vᵀ)
    let T := fun x => cfc Real.sqrt (M x) * L
    let w : ((Fin m × A) × (B × Fin m)) → ℂ := fun ix =>
      if ix.1.1 = ix.2.2 then T ix.1.1 ix.1.2 ix.2.1 else 0
    measurementOutput M (pureDensity (maxEntangledKet d U V)) =
      pureDensity (WithLp.toLp 2 w) := by
  dsimp only
  have hk (i : A) (j : B) : maxEntangledKet d U V (i,j) =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (U * Vᵀ) i j := by
    simp [maxEntangledKet, Matrix.mul_apply]
  have ht (x : Fin m) (i : A) (j : B) : (cfc Real.sqrt (M x) *
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • (U * Vᵀ)) i j =
      ∑ k, cfc Real.sqrt (M x) i k * maxEntangledKet d U V (k,j) := by
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hk]
  ext ⟨⟨x,i⟩,j,y⟩ ⟨⟨x',i'⟩,j',y'⟩
  simp only [measurementOutput, pureDensity, Matrix.of_apply]
  change (if x = y ∧ x' = y' then _ else 0) =
    (if x = y then _ else 0) * conj (if x' = y' then _ else 0)
  by_cases hxy : x = y <;> by_cases hxy' : x' = y'
  all_goals simp only [hxy, hxy', and_true, and_false, false_and, if_true, if_false,
    map_zero, zero_mul, mul_zero]
  rw [ht, ht, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  ring

private theorem u_full {d : ℕ} (U : Matrix A (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (hdA : d = Fintype.card A) : U * Uᴴ = 1 := by
  let e : A ≃ Fin d := (Fintype.equivFin A).trans (finCongr hdA.symm)
  exact (Matrix.mul_eq_one_comm_of_equiv e).mpr hU

private theorem v_transpose_isometry {d : ℕ} (V : Matrix B (Fin d) ℂ) (hV : Vᴴ * V = 1) :
    Vᵀ * (Vᵀ)ᴴ = 1 := by
  have ht := congrArg Matrix.transpose hV
  simpa only [transpose_mul, transpose_one, conjTranspose_transpose, transpose_conjTranspose] using ht

private theorem normalized_branches {d m : ℕ} (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hdA : d = Fintype.card A)
    (M : Fin m → Matrix A A ℂ) (hM : IsPOVM M) :
    let F := U * Vᵀ
    let s := (Real.sqrt (d : ℝ))⁻¹
    let T := fun x => cfc Real.sqrt (M x) * ((s : ℂ) • F)
    let W := Fᴴ
    ∀ x, T x * (T x)ᴴ = (((d : ℝ)⁻¹ : ℝ) : ℂ) • M x ∧
      (T x)ᴴ * T x = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (W * M x * Wᴴ) := by
  dsimp only
  let F := U * Vᵀ
  let H := fun x => cfc Real.sqrt (M x)
  let s := (Real.sqrt (d : ℝ))⁻¹
  have hF : F * Fᴴ = 1 := by
    dsimp only [F]
    rw [conjTranspose_mul, ← Matrix.mul_assoc (U * Vᵀ), Matrix.mul_assoc U,
      v_transpose_isometry V hV, Matrix.mul_one, u_full U hU hdA]
  intro x
  obtain ⟨hHx, hHsq⟩ := sqrt_psd (M x) (hM.1 x)
  change (H x)ᴴ = H x at hHx
  change H x * H x = M x at hHsq
  change (H x * ((s : ℂ) • F)) * (H x * ((s : ℂ) • F))ᴴ = _ ∧ _
  simp only [Matrix.mul_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, s, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg d), conjTranspose_mul, hHx, conjTranspose_conjTranspose]
  constructor
  · rw [← Matrix.mul_assoc (H x * F), Matrix.mul_assoc (H x) F,
      hF, Matrix.mul_one, hHsq]
  · have hs : cfc Real.sqrt (M x) * cfc Real.sqrt (M x) = M x := hHsq
    have hh : (cfc Real.sqrt (M x))ᴴ = cfc Real.sqrt (M x) := hHx
    rw [hh, Matrix.mul_assoc (Vᵀᴴ * Uᴴ), ← Matrix.mul_assoc (cfc Real.sqrt (M x)),
      hs, ← Matrix.mul_assoc (Vᵀᴴ * Uᴴ)]

private theorem normalized_branch_sum {d m : ℕ} (hdA : d = Fintype.card A)
    (M : Fin m → Matrix A A ℂ) (hM : IsPOVM M) :
    (∑ x, (M x).trace.re) = d := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, hM.2, Matrix.trace_one, Complex.natCast_re, hdA]

private def flaggedColumn {m : ℕ} (H : Fin m → Matrix A A ℂ) :
    Matrix ((Fin m × A) × Fin m) A ℂ :=
  fun ix k => if ix.1.1 = ix.2 then H ix.1.1 ix.1.2 k else 0

private theorem flagged_isometry {m : ℕ} (M : Fin m → Matrix A A ℂ) (hM : IsPOVM M) :
    (flaggedColumn (fun x => cfc Real.sqrt (M x)))ᴴ *
      flaggedColumn (fun x => cfc Real.sqrt (M x)) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, flaggedColumn, Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ k, conj (cfc Real.sqrt (M x) k i) * cfc Real.sqrt (M x) k j := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    _ = _ := by
      have hs (x : Fin m) : (cfc Real.sqrt (M x))ᴴ * cfc Real.sqrt (M x) = M x := by
        obtain ⟨h, hsq⟩ := sqrt_psd _ (hM.1 x)
        rwa [h.eq]
      have he (x : Fin m) : (∑ k, conj (cfc Real.sqrt (M x) k i) * cfc Real.sqrt (M x) k j) = M x i j :=
        congr_fun (congr_fun (hs x) i) j
      simp_rw [he, ← Matrix.sum_apply, hM.2]

private theorem ac_gram {m : ℕ} (D : Matrix ((Fin m × A) × Fin m) B ℂ)
    (w : ((Fin m × A) × (B × Fin m)) → ℂ)
    (hw : ∀ x i b y, w ((x,i),(b,y)) = D ((x,i),y) b) :
    marginalAC (pureDensity (WithLp.toLp 2 w)) = D * Dᴴ := by
  ext ⟨⟨x,i⟩,y⟩ ⟨⟨x',i'⟩,y'⟩
  change ∑ b : B, w ((x,i),(b,y)) * conj (w ((x',i'),(b,y'))) = _
  simp only [hw, Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply]

private theorem embed_action_gram {m : ℕ}
    (K : Matrix ((Fin m × A) × Fin m) ((Fin m × A) × Fin m) ℂ)
    (D : Matrix ((Fin m × A) × Fin m) B ℂ)
    (w : ((Fin m × A) × (B × Fin m)) → ℂ)
    (hw : ∀ x i b y, w ((x,i),(b,y)) = D ((x,i),y) b) :
    ∀ x i b y, (embedAC (B := B) K *ᵥ w) ((x,i),(b,y)) = (K * D) ((x,i),y) b := by
  intro x i b y
  simp only [mulVec, dotProduct, embedAC, Fintype.sum_prod_type, hw, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x' _
  apply Finset.sum_congr rfl
  intro i' _
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [Ne.symm hb']
  · simp

private theorem coeff_matrix_coisometry {d : ℕ} (U : Matrix A (Fin d) ℂ)
    (V : Matrix B (Fin d) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hdA : d = Fintype.card A) : (U * Vᵀ) * (U * Vᵀ)ᴴ = 1 := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc (U * Vᵀ), Matrix.mul_assoc U,
    v_transpose_isometry V hV, Matrix.mul_one, u_full U hU hdA]

private theorem flagged_mul {m : ℕ} (H : Fin m → Matrix A A ℂ) (C : Matrix A B ℂ) :
    ∀ x i j y, (flaggedColumn H * C) ((x,i),y) j = if x = y then (H x * C) i j else 0 := by
  intro x i j y
  by_cases h : x = y <;> simp [Matrix.mul_apply, flaggedColumn, h]

private theorem cfc_mul_pos_scalar [DecidableEq A] (H : Matrix A A ℂ) (hH : H.PosSemidef) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : 0 < t) :
    supportPower ((r : ℂ) • H) t = ((r ^ t : ℝ) : ℂ) • supportPower H t := by
  let f : ℝ → ℝ := fun u => if u = 0 then 0 else u ^ t
  have hsc : cfc (fun u : ℝ => r * u) H = (r : ℂ) • H := by
    rw [cfc_const_mul_id _ _ hH.isHermitian.isSelfAdjoint]
    rfl
  change cfc f ((r : ℂ) • H) = _
  rw [← hsc, ← cfc_comp' f (fun u : ℝ => r * u) H
    ((H.finite_real_spectrum.image _).continuousOn f) (by fun_prop) hH.isHermitian.isSelfAdjoint]
  have hsc' : cfc (fun u : ℝ => (r ^ t) * f u) H = ((r ^ t : ℝ) : ℂ) • supportPower H t := by
    rw [cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn f)]
    rfl
  rw [← hsc']
  apply cfc_congr
  intro u hu
  have hp := spectrum_nonneg_of_nonneg hH.nonneg hu
  by_cases hz : u = 0
  · simp [hz, f]
  · simp [Function.comp_def, f, hz, hr.ne', Real.mul_rpow hr.le hp]

private theorem cfc_transpose [DecidableEq B] (K : Matrix B B ℂ) (hK : K.IsHermitian) (f : ℝ → ℝ)
    (hf : f 0 = 0) : cfc f Kᵀ = (cfc f K)ᵀ := by
  let U : Matrix B B ℂ := hK.eigenvectorUnitary
  let D : Matrix B B ℂ := diagonal (fun i => (hK.eigenvalues i : ℂ))
  let V := Uᴴᵀ
  have hU₁ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp)
  have hVt : Vᴴ = Uᵀ := by
    ext i j
    change star (star (U j i)) = U j i
    exact star_star _
  have hV : Vᴴ * V = 1 := by
    rw [hVt]
    change Uᵀ * Uᴴᵀ = 1
    rw [← transpose_mul, hU₁, transpose_one]
  have he : Kᵀ = V * D * Vᴴ := by
    conv_lhs => rw [hK.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (U * D * Uᴴ)ᵀ = V * D * Vᴴ
    rw [hVt]
    simp [V, transpose_mul, D, Matrix.mul_assoc]
  rw [he, cfc_isometry V hV D hD f hf]
  have hD' : cfc f D = diagonal (fun i => (f (hK.eigenvalues i) : ℂ)) := cfc_diag_real _ _
  rw [hD', cfc_spectral K hK f]
  rw [hVt]
  simp [V, U, transpose_mul, Matrix.mul_assoc]

private theorem supportPower_trace (H : Matrix A A ℂ) (hH : H.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (supportPower H t).trace.re = ∑ i, (hH.isHermitian.eigenvalues i) ^ t := by
  unfold supportPower
  rw [cfc_spectral H hH.isHermitian, trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.ofReal_re]
  split_ifs with h
  · rw [h, Real.zero_rpow ht.ne']
  · rfl

private theorem psd_trace_real (H : Matrix A A ℂ) (hH : H.PosSemidef) :
    H.trace = (H.trace.re : ℂ) := by
  have hh := Complex.nonneg_iff.mp hH.trace_nonneg
  exact Complex.ext (by simp) (by simpa using hh.2.symm)

private theorem psd_trace_sum (H : Matrix A A ℂ) (hH : H.PosSemidef) :
    H.trace.re = ∑ i, hH.isHermitian.eigenvalues i := by
  rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  rfl

private theorem trace_power_bounds (H : Matrix A A ℂ) (hH : H.PosSemidef) {t : ℝ} (ht : 0 < t) :
    let p := H.trace.re
    let q := (supportPower H t).trace.re
    0 ≤ p ∧ 0 ≤ q ∧ (0 < p → 0 < q) ∧
    (t ≤ 1 → p ^ t ≤ q) ∧ (1 ≤ t → q ≤ p ^ t) := by
  dsimp only
  rw [psd_trace_sum H hH, supportPower_trace H hH ht]
  let l := hH.isHermitian.eigenvalues
  let p := ∑ i, l i
  have hl : ∀ i, 0 ≤ l i := hH.eigenvalues_nonneg
  have hp : 0 ≤ p := Finset.sum_nonneg fun i _ => hl i
  have hq : 0 ≤ ∑ i, l i ^ t := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hl i) _
  change 0 ≤ p ∧ 0 ≤ (∑ i, l i ^ t) ∧ (0 < p → 0 < (∑ i, l i ^ t)) ∧
    (t ≤ 1 → p ^ t ≤ (∑ i, l i ^ t)) ∧ (1 ≤ t → (∑ i, l i ^ t) ≤ p ^ t)
  refine ⟨hp, hq, ?_, ?_, ?_⟩
  · intro hp'
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hl i)).mp hp'
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi t)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hl j) _) (Finset.mem_univ i))
  · intro ht'
    by_cases hp' : p = 0
    · rw [hp', Real.zero_rpow ht.ne']
      exact hq
    · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp')
      have hle (i : A) : l i ≤ p := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)
      have hpoint (i : A) : l i * p ^ (t - 1) ≤ l i ^ t := by
        by_cases hz : l i = 0
        · simp [hz, Real.zero_rpow ht.ne']
        have hi : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hz)
        have h := Real.rpow_le_rpow_of_nonpos hi (hle i) (by linarith : t - 1 ≤ 0)
        calc
          _ ≤ l i * l i ^ (t - 1) := mul_le_mul_of_nonneg_left h (hl i)
          _ = _ := by
            nth_rw 1 [← Real.rpow_one (l i)]
            rw [← Real.rpow_add hi]
            congr 1
            ring
      calc
        p ^ t = p * p ^ (t - 1) := by
          nth_rw 2 [← Real.rpow_one p]
          rw [← Real.rpow_add hpp]
          congr 1
          ring
        _ = ∑ i, l i * p ^ (t - 1) := Finset.sum_mul Finset.univ l (p ^ (t-1))
        _ ≤ _ := Finset.sum_le_sum fun i _ => hpoint i
  · intro ht'
    have hle (i : A) : l i ≤ p := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)
    by_cases hp' : p = 0
    · have hz (i : A) : l i = 0 := le_antisymm (hp' ▸ hle i) (hl i)
      simp [hz, hp', Real.zero_rpow ht.ne']
    · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp')
      have hpoint (i : A) : l i ^ t ≤ l i * p ^ (t - 1) := by
        by_cases hz : l i = 0
        · simp [hz, Real.zero_rpow ht.ne']
        have hi : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hz)
        have h := Real.rpow_le_rpow (hl i) (hle i) (by linarith : 0 ≤ t - 1)
        calc
          _ = l i * l i ^ (t - 1) := by
            nth_rw 2 [← Real.rpow_one (l i)]
            rw [← Real.rpow_add hi]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (hl i)
      calc
        _ ≤ ∑ i, l i * p ^ (t - 1) := Finset.sum_le_sum fun i _ => hpoint i
        _ = p * p ^ (t - 1) := (Finset.sum_mul ..).symm
        _ = p ^ t := by
          nth_rw 1 [← Real.rpow_one p]
          rw [← Real.rpow_add hpp]
          congr 1
          ring

private def branchValue (a r p q : ℝ) : ℝ :=
  if 0 < p then (r ^ (1/a) * p ^ ((a-1)/a)) * q else 0

private theorem branchValue_ref {a r p : ℝ} (ha : a ≠ 0) (hp : 0 ≤ p) :
    branchValue a r p (p ^ (1/a)) = r ^ (1/a) * p := by
  by_cases hp' : 0 < p
  · unfold branchValue
    rw [if_pos hp', mul_assoc, ← Real.rpow_add hp']
    have he : (a-1)/a + 1/a = 1 := by field_simp; ring
    rw [he, Real.rpow_one]
  · have hz : p = 0 := le_antisymm (le_of_not_gt hp') hp
    simp [branchValue, hz]

private theorem scalar_lower {X : Type} [Fintype X] {a r : ℝ} (ha : 0 < a) (ha' : a ≠ 1)
    (hr : 0 < r) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hqp : ∀ x, 0 < p x → 0 < q x) (hs : ∑ x, p x = r⁻¹)
    (hl : ∀ x, 1/a ≤ 1 → p x ^ (1/a) ≤ q x)
    (hu : ∀ x, 1 ≤ 1/a → q x ≤ p x ^ (1/a)) :
    Real.log r⁻¹ ≤ a / (a-1) * Real.log (∑ x, branchValue a r (p x) (q x)) := by
  let F := ∑ x, branchValue a r (p x) (q x)
  let G := r ^ (1/a - 1)
  have hG : 0 < G := Real.rpow_pos_of_pos hr _
  have hF : 0 < F := by
    have hs' : 0 < ∑ x, p x := hs ▸ inv_pos.mpr hr
    obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hs'
    have hterm : 0 < branchValue a r (p x) (q x) := by
      rw [branchValue, if_pos hx]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hx _)) (hqp x hx)
    change 0 < ∑ i, branchValue a r (p i) (q i)
    refine lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i => branchValue a r (p i) (q i)) (fun i _ => ?_) (Finset.mem_univ x))
    by_cases hi : 0 < p i
    · rw [branchValue, if_pos hi]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (hp i) _)) (hq i)
    · simp [branchValue, hi]
  have href : (∑ x, branchValue a r (p x) (p x ^ (1/a))) = G := by
    simp_rw [branchValue_ref ha.ne' (hp _), ← Finset.mul_sum, hs, G, sub_eq_add_neg, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have he : a / (a-1) * Real.log G = Real.log r⁻¹ := by
    rw [Real.log_inv, show G = r ^ (1/a-1) from rfl, Real.log_rpow hr]
    field_simp [ha.ne', sub_ne_zero.mpr ha']
    ring
  rw [← he]
  by_cases ha₁ : 1 < a
  · have ht : 1/a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
    have hGF : G ≤ F := by
      rw [← href]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 < p x
      · simp only [branchValue, if_pos hx]
        exact mul_le_mul_of_nonneg_left (hl x ht) (by positivity)
      · simp [branchValue, hx]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hG hGF) (by positivity)
  · have ha₁' : a < 1 := lt_of_le_of_ne (le_of_not_gt ha₁) ha'
    have ht : 1 ≤ 1/a := (le_div_iff₀ ha).mpr (by linarith)
    have hFG : F ≤ G := by
      rw [← href]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 < p x
      · simp only [branchValue, if_pos hx]
        exact mul_le_mul_of_nonneg_left (hu x ht) (by positivity)
      · simp [branchValue, hx]
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hF hFG)
      (div_nonpos_of_nonneg_of_nonpos ha.le (by linarith))

private theorem branch_trace {B A : Type} [Fintype B] [Fintype A]
    [DecidableEq B] [DecidableEq A]
    (W : Matrix B A ℂ) (hW : Wᴴ * W = 1) (M : Matrix A A ℂ) (hM : M.PosSemidef)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let p := M.trace.re
    let g := if r * p = 0 then 0 else (r * p) ^ ((a-1)/2)
    (supportPower (((r ^ (2-a) * (g * g) : ℝ) : ℂ) • (W * M * Wᴴ)ᵀ) (1/a)).trace.re =
      branchValue a r p (supportPower M (1/a)).trace.re := by
  dsimp only
  let p := M.trace.re
  have hp : 0 ≤ p := (Complex.nonneg_iff.mp hM.trace_nonneg).1
  let f : ℝ → ℝ := fun u => if u = 0 then 0 else u ^ (1/a)
  have hf : f 0 = 0 := by simp [f]
  have hC : (W * M * Wᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hM.conjTranspose_mul_mul_same Wᴴ
  by_cases hp' : 0 < p
  · have hpr := mul_pos hr hp'
    rw [if_neg hpr.ne', branchValue, if_pos hp']
    let g := (r * p) ^ ((a-1)/2)
    have hg : 0 < g := Real.rpow_pos_of_pos hpr _
    rw [cfc_mul_pos_scalar _ (posSemidef_transpose_iff.mpr hC) (mul_pos (Real.rpow_pos_of_pos hr _) (mul_pos hg hg)) (by positivity)]
    change (((↑((r ^ (2-a) * (g * g)) ^ (1/a))) : ℂ) • cfc f (W * M * Wᴴ)ᵀ).trace.re = _
    rw [cfc_transpose _ hC.isHermitian f hf, cfc_isometry W hW M hM.isHermitian f hf,
      trace_smul, trace_transpose, trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    change ((↑((r ^ (2-a) * (g * g)) ^ (1/a)) : ℂ) * (cfc f M).trace).re = _
    rw [Complex.re_ofReal_mul]
    congr 1
    dsimp only [g]
    rw [← Real.rpow_add hpr, Real.mul_rpow hr.le hp, ← mul_assoc, ← Real.rpow_add hr, Real.mul_rpow]
    · rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hp]
      have he₁ : (2-a + ((a-1)/2 + (a-1)/2)) * (1/a) = 1/a := by ring
      have he₂ : ((a-1)/2 + (a-1)/2) * (1/a) = (a-1)/a := by ring
      rw [he₁, he₂]
    · positivity
    · positivity
  · have hz : p = 0 := le_antisymm (le_of_not_gt hp') hp
    simp [p] at hz
    simp [hz, branchValue, supportPower]

private theorem objective_from_blocks {E X B : Type} [Fintype E] [Fintype X] [Fintype B]
    [DecidableEq E] [DecidableEq X] [DecidableEq B]
    (rho : Matrix (E × (B × X)) (E × (B × X)) ℂ) {a : ℝ} (ha : a ≠ 1)
    (g : X → ℝ) (J : X → Matrix B B ℂ)
    (hXPower : supportPower (traceLeft (traceLeft rho)) ((a-1)/2) = diagonal (fun x => (g x : ℂ)))
    (hSand :
      let R := embedAC (B := B) (supportPower (marginalAC rho) ((1-a)/2))
      traceLeft (R * supportPower rho a * R) = blockDiagonal J) :
    renyiCMI a rho = a / (a-1) * Real.log
      (supportPower (blockDiagonal (fun x => ((g x * g x : ℝ) : ℂ) • J x)) (1/a)).trace.re := by
  have hE : (‹DecidableEq E› : DecidableEq E) = Classical.decEq E := Subsingleton.elim _ _
  have hX : (‹DecidableEq X› : DecidableEq X) = Classical.decEq X := Subsingleton.elim _ _
  have hB : (‹DecidableEq B› : DecidableEq B) = Classical.decEq B := Subsingleton.elim _ _
  cases hE
  cases hX
  cases hB
  unfold renyiCMI
  rw [if_neg ha]
  dsimp only
  dsimp only at hSand
  rw [hSand, hXPower, dia_sandwich g J]

/-- The scalar in the logarithm is a sum of contributions from the outcome blocks. -/
private theorem block_measurement_value {E X A B : Type} [Fintype E] [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq E] [DecidableEq X] [DecidableEq A] [DecidableEq B]
    (rho : Matrix (E × (B × X)) (E × (B × X)) ℂ) {a r : ℝ} (ha : 0 < a) (ha' : a ≠ 1)
    (hr : 0 < r) (M : X → Matrix A A ℂ) (hM : ∀ x, (M x).PosSemidef)
    (W : Matrix B A ℂ) (hW : Wᴴ * W = 1)
    (hXPow : supportPower (traceLeft (traceLeft rho)) ((a-1)/2) =
      diagonal (fun x => ((if r * (M x).trace.re = 0 then 0 else
        (r * (M x).trace.re) ^ ((a-1)/2) : ℝ) : ℂ)))
    (hSand :
      let R := embedAC (B := B) (supportPower (marginalAC rho) ((1-a)/2))
      traceLeft (R * supportPower rho a * R) =
        blockDiagonal (fun x => ((r ^ (2-a) : ℝ) : ℂ) • (W * M x * Wᴴ)ᵀ)) :
    renyiCMI a rho = a/(a-1) * Real.log (∑ x, branchValue a r (M x).trace.re
        (supportPower (M x) (1/a)).trace.re) := by
  let K := fun x => (W * M x * Wᴴ)ᵀ
  have hK (x : X) : (K x).IsHermitian := by
    apply Matrix.PosSemidef.isHermitian
    apply posSemidef_transpose_iff.mpr
    simpa only [conjTranspose_conjTranspose] using (hM x).conjTranspose_mul_mul_same Wᴴ
  let g := fun x => if r * (M x).trace.re = 0 then 0 else (r * (M x).trace.re) ^ ((a-1)/2)
  let J := fun x => ((r ^ (2-a) : ℝ) : ℂ) • K x
  have hZ : ∀ x, (((g x * g x : ℝ) : ℂ) • J x).IsHermitian := by
    intro x
    exact ((hK x).smul (by simp [IsSelfAdjoint] :
      IsSelfAdjoint ((r ^ (2-a) : ℝ) : ℂ))).smul
      (by simp [IsSelfAdjoint] : IsSelfAdjoint ((g x * g x : ℝ) : ℂ))
  rw [objective_from_blocks _ ha' g J hXPow hSand]
  let f : ℝ → ℝ := fun u => if u = 0 then 0 else u ^ (1/a)
  let blocks : X → Matrix B B ℂ := fun x => ((g x * g x : ℝ) : ℂ) • J x
  have hb := cfc_block blocks hZ f (by simp [f])
  change a / (a-1) * Real.log (cfc f (blockDiagonal blocks)).trace.re = _
  rw [hb, trace_blockDiagonal, Complex.re_sum]
  apply congrArg (fun z : ℝ => a / (a-1) * Real.log z)
  apply Finset.sum_congr rfl
  intro x _
  change (supportPower (((g x * g x : ℝ) : ℂ) • J x) (1/a)).trace.re = _
  have he (x : X) : (((g x * g x : ℝ) : ℂ) • J x) =
      ((r ^ (2-a) * (g x * g x) : ℝ) : ℂ) • K x := by
    dsimp only [J]
    rw [smul_smul, ← Complex.ofReal_mul,
      mul_comm (g x * g x) (r ^ (2-a))]
  rw [he]
  exact branch_trace W hW (M x) (hM x) ha hr

private theorem measurement_sandwich {E B X : Type} [Fintype E] [Fintype B] [Fintype X]
    [DecidableEq E] [DecidableEq B] [DecidableEq X]
    (w : E × (B × X) → ℂ) (R : Matrix (E × (B × X)) (E × (B × X)) ℂ)
    (hR : R.IsHermitian) (K : X → Matrix B B ℂ) {r a k : ℝ} (hr : 0 < r)
    (hk : k = r ^ ((1-a)/2)) (hRw : R *ᵥ w = (k : ℂ) • w)
    (hPow : supportPower (pureDensity (WithLp.toLp 2 w)) a = pureDensity (WithLp.toLp 2 w))
    (hBX : traceLeft (pureDensity (WithLp.toLp 2 w)) = blockDiagonal (fun x => (r : ℂ) • K x)) :
    traceLeft (R * supportPower (pureDensity (WithLp.toLp 2 w)) a * R) =
      blockDiagonal (fun x => ((r ^ (2-a) : ℝ) : ℂ) • K x) := by
  rw [hPow, sandwich_ket R hR w, hRw, ← ket_outer]
  have he : ketColumn ((k : ℂ) • w) = (k : ℂ) • ketColumn w := rfl
  rw [he, scale_outer, ket_outer, show k * k = r ^ (1-a) by
    rw [hk, ← Real.rpow_add hr]; congr 1 <;> ring]
  have hs (z : ℂ) (Q : Matrix (E × (B × X)) (E × (B × X)) ℂ) :
      traceLeft (z • Q) = z • traceLeft Q := by
    ext i j
    change (∑ e : E, z * Q (e,i) (e,j)) = z * (∑ e : E, Q (e,i) (e,j))
    exact (Finset.mul_sum Finset.univ (fun e : E => Q (e,i) (e,j)) z).symm
  rw [hs, hBX, ← blockDiagonal_smul]
  congr 1
  funext x
  change ((↑(r ^ (1-a)) : ℂ) • ((r : ℂ) • K x)) = _
  have hscalar : r ^ (1-a) * r = r ^ (2-a) := by
    nth_rw 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [smul_smul, ← Complex.ofReal_mul, hscalar]

/-- Evaluate the CMI of the full coherent dilation of an arbitrary POVM. -/
private theorem measurement_value {d m : ℕ} (hd : 0 < d) (hdA : d = Fintype.card A)
    (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M : Fin m → Matrix A A ℂ) (hM : IsPOVM M) {a : ℝ} (ha : 0 < a) (ha' : a ≠ 1) :
    renyiCMI a (measurementOutput M (pureDensity (maxEntangledKet d U V))) =
      a/(a-1) * Real.log (∑ x, branchValue a (d : ℝ)⁻¹ (M x).trace.re
        (supportPower (M x) (1/a)).trace.re) := by
  let r := (d : ℝ)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let F := U * Vᵀ
  let W := Fᴴ
  have hF : F * Fᴴ = 1 := coeff_matrix_coisometry U V hU hV hdA
  have hW : Wᴴ * W = 1 := by simpa [W] using hF
  let s := (Real.sqrt (d : ℝ))⁻¹
  let L := (s : ℂ) • F
  let H := fun x => cfc Real.sqrt (M x)
  let C := flaggedColumn H
  have hC : Cᴴ * C = 1 := flagged_isometry M hM
  let T := fun x => H x * L
  let D := C * L
  let w : ((Fin m × A) × (B × Fin m)) → ℂ := fun ix =>
    if ix.1.1 = ix.2.2 then T ix.1.1 ix.1.2 ix.2.1 else 0
  have hw : ∀ x i b y, w ((x,i),(b,y)) = if x = y then T x i b else 0 := fun _ _ _ _ => rfl
  have hwD (x i b y) : w ((x,i),(b,y)) = D ((x,i),y) b := (flagged_mul H L x i b y).symm
  have hOut := measurement_ket U V M
  change measurementOutput M (pureDensity (maxEntangledKet d U V)) =
    pureDensity (WithLp.toLp 2 w) at hOut
  have hL : L * Lᴴ = (r : ℂ) • (1 : Matrix A A ℂ) := by
    dsimp only [L]
    rw [scale_outer, hF, show s * s = r from sqrt_d_coeff d]
  have hAC : marginalAC (pureDensity (WithLp.toLp 2 w)) = (r : ℂ) • (C * Cᴴ) := by
    rw [ac_gram D w hwD]
    change (C * L) * (C * L)ᴴ = _
    rw [conjTranspose_mul, ← Matrix.mul_assoc (C * L), Matrix.mul_assoc C L,
      hL, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hDtrace : (Dᴴ * D).trace = 1 := by
    change ((C * L)ᴴ * (C * L)).trace = 1
    rw [conjTranspose_mul, ← Matrix.mul_assoc (Lᴴ * Cᴴ), Matrix.mul_assoc Lᴴ,
      hC, Matrix.mul_one, trace_mul_comm, hL, trace_smul, trace_one, ← hdA]
    change (↑r : ℂ) * (d : ℂ) = 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    norm_cast
    exact inv_mul_cancel₀ (by positivity : (d : ℝ) ≠ 0)
  have hwNorm : ∑ i, conj (w i) * w i = 1 := by
    let e : ((Fin m × A) × (B × Fin m)) ≃ (((Fin m × A) × Fin m) × B) :=
      (Equiv.prodCongr (Equiv.refl (Fin m × A)) (Equiv.prodComm B (Fin m))).trans
        (Equiv.prodAssoc (Fin m × A) (Fin m) B).symm
    have hsum : (∑ i, conj (w i) * w i) = ∑ i, conj (D (e i).1 (e i).2) * D (e i).1 (e i).2 := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨x,i⟩,b,y⟩ _
      exact congrArg (fun z : ℂ => conj z * z) (hwD x i b y)
    rw [hsum, flatten_gram D e, hDtrace]
  let P := C * Cᴴ
  have hPD : P * D = D := by
    change (C * Cᴴ) * (C * L) = C * L
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
  let k := r ^ ((1-a)/2)
  let R := embedAC (B := B) (supportPower (marginalAC (pureDensity (WithLp.toLp 2 w))) ((1-a)/2))
  have hR : R.IsHermitian := embed_hermitian _ (cfc_predicate _ _)
  have hRw : R *ᵥ w = (k : ℂ) • w := by
    have he : R = embedAC (B := B) ((k : ℂ) • P) := by
      dsimp only [R, k, P]
      rw [hAC]
      congr 1
      exact power_scaled_projection C hC hr.ne' _
    funext ⟨⟨x,i⟩,b,y⟩
    rw [he, embed_action_gram ((k : ℂ) • P) D w hwD x i b y,
      Matrix.smul_mul, hPD, Matrix.smul_apply, Pi.smul_apply, hwD]
  have hPow : supportPower (pureDensity (WithLp.toLp 2 w)) a = pureDensity (WithLp.toLp 2 w) :=
    power_pure w hwNorm a
  let K := fun x => (W * M x * Wᴴ)ᵀ
  have htraceK (x : Fin m) : (K x).trace = ((M x).trace.re : ℂ) := by
    dsimp only [K]
    rw [trace_transpose, trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    exact psd_trace_real _ (hM.1 x)
  have hBX : traceLeft (pureDensity (WithLp.toLp 2 w)) = blockDiagonal (fun x => (r : ℂ) • K x) := by
    rw [bx_block T w hw]
    congr 1
    funext x
    have hh := (normalized_branches U V hU hV hdA M hM x).2
    change (T x)ᴴ * T x = (r : ℂ) • (W * M x * Wᴴ) at hh
    rw [hh, transpose_smul]
  have hX : traceLeft (traceLeft (pureDensity (WithLp.toLp 2 w))) =
      diagonal (fun x => ((r * (M x).trace.re : ℝ) : ℂ)) := by
    rw [hBX, x_block]
    congr 1
    funext x
    rw [trace_smul, htraceK, Complex.ofReal_mul]
    rfl
  let g := fun x => if r * (M x).trace.re = 0 then 0 else (r * (M x).trace.re) ^ ((a-1)/2)
  have hXPow : supportPower (traceLeft (traceLeft (pureDensity (WithLp.toLp 2 w)))) ((a-1)/2) =
      diagonal (fun x => (g x : ℂ)) := by
    rw [hX, supportPower, cfc_diag_real]
    rfl
  have hSand := measurement_sandwich w R hR K hr rfl hRw hPow hBX
  rw [hOut]
  exact block_measurement_value _ ha ha' hr M hM.1 W hW hXPow hSand

private theorem basis_measurement {d : ℕ} (e : Fin d ≃ A) (t : ℝ) :
    ∃ M : Fin d → Matrix A A ℂ, IsPOVM M ∧
      ∀ x, (M x).trace.re = 1 ∧ (supportPower (M x) t).trace.re = 1 := by
  let f (x : Fin d) (i : A) : ℝ := if i = e x then 1 else 0
  let M (x : Fin d) : Matrix A A ℂ := diagonal (fun i => (f x i : ℂ))
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · intro x
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : i = e x <;> simp [f, h]
  · ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sum_apply, M, diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp [f]
      · intro j _ hj
        have he : i ≠ e j := by
          intro he
          apply hj
          exact (e.symm_apply_eq.mpr he).symm
        simp [f, he]
      · simp
    · simp [Matrix.sum_apply, M, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · intro x
    have htrace : (M x).trace = 1 := by
      dsimp only [M]
      rw [trace_diagonal, Finset.sum_eq_single (e x)]
      · simp [f]
      · intro i _ hi
        simp [f, hi]
      · simp
    have hpow : supportPower (M x) t = M x := by
      unfold supportPower M
      rw [cfc_diag_real]
      congr 1
      funext i
      by_cases h : i = e x <;> simp [f, h]
    simp [htrace, hpow]

private theorem discord_value {d : ℕ} (hd : 0 < d) (hdA : d = Fintype.card A)
    (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (a : ℝ) (ha : 0 < a) (ha' : a ≠ 1) :
    renyiDiscord a (pureDensity (maxEntangledKet d U V)) = (Real.log (d : ℝ) : EReal) := by
  let r := (d : ℝ)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < 1/a := by positivity
  unfold renyiDiscord
  apply le_antisymm
  · let e : Fin d ≃ A := (finCongr hdA).trans (Fintype.equivFin A).symm
    obtain ⟨M, hM, htr⟩ := basis_measurement (A := A) e (1/a)
    have hval : renyiCMI a (measurementOutput M (pureDensity (maxEntangledKet d U V))) = Real.log (d : ℝ) := by
      rw [measurement_value hd hdA U V hU hV M hM ha ha']
      have hsum : (∑ x, branchValue a r (M x).trace.re (supportPower (M x) (1/a)).trace.re) =
          r ^ (1/a - 1) := by
        have he (x : Fin d) : branchValue a r (M x).trace.re (supportPower (M x) (1/a)).trace.re = r ^ (1/a) := by
          rw [(htr x).1, (htr x).2]
          simp [branchValue]
        simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_one]
        rw [show r⁻¹ = (d : ℝ) by simp [r], mul_comm]
      change a / (a-1) * Real.log (∑ x, branchValue a r (M x).trace.re
        (supportPower (M x) (1/a)).trace.re) = _
      rw [hsum, Real.log_rpow hr, show Real.log (d : ℝ) = -Real.log r by simp [r, Real.log_inv]]
      field_simp [ha.ne', sub_ne_zero.mpr ha']
      ring
    exact sInf_le ⟨d, hd, M, hM, by rw [hval]⟩
  · apply le_sInf
    rintro v ⟨m, hm, M, hM, rfl⟩
    rw [EReal.coe_le_coe_iff, measurement_value hd hdA U V hU hV M hM ha ha']
    let p := fun x => (M x).trace.re
    let q := fun x => (supportPower (M x) (1/a)).trace.re
    have hb (x : Fin m) := trace_power_bounds (M x) (hM.1 x) ht
    have hs : (∑ x, p x) = r⁻¹ := by simpa [r] using normalized_branch_sum hdA M hM
    have hl := scalar_lower ha ha' hr p q (fun x => (hb x).1) (fun x => (hb x).2.1)
      (fun x => (hb x).2.2.1) hs (fun x => (hb x).2.2.2.1) (fun x => (hb x).2.2.2.2)
    simpa [r, p, q] using hl

end MaximallyEntangledDiscord

open QAlgorithms.Papers.Independent.Intakenext100.P56

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Rényi discord of a maximally entangled ket of full Schmidt rank on the measured side. -/
theorem solution {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : ℝ) (ha : DPOrder a)
    (d : ℕ) (hd : 0 < d) (hdA : d = Fintype.card A)
    (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    renyiDiscord a (pureDensity (maxEntangledKet d U V)) =
      (Real.log (Fintype.card A) : EReal) := by
  rw [← hdA]
  exact MaximallyEntangledDiscord.discord_value hd hdA U V hU hV a ha.1.1 ha.1.2
