-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.renyi_channel_limit
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:13:24.642994+00:00
-- url     : https://prove2.me/submissions/7b8b6664-d420-4b0f-ad4c-f2ff6970ceab

import Definitions.hex_f9.hex_07.Def_QAlgorithms_Papers_Independent_Dependency50_P09
import Theorems.hex_37.hex_1c.Thm_QAlgorithms_Papers_Independent_Dependency50_P28_Lieb_Thirring

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Topology Kronecker MatrixOrder Matrix.Norms.L2Operator
open Set Filter Matrix Real QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)

attribute [local instance] Classical.propDecidable Classical.decEq

section MatrixLemmas

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma spectral_cfc_cont {A : Matrix I I ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (finite_range _).continuousOn _

private lemma spectral_cfc_mul {A : Matrix I I ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (spectral_cfc_cont hA _) (spectral_cfc_cont hA _)).symm

private lemma spectral_cfc_psd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hf i

private lemma spectral_cfc_pd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply (Unitary.isUnit_coe (U := hA.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.zero_lt_real.mpr (hf i)

/-- Finite spectra allow one interpolating polynomial on both spectra. -/
private lemma spectral_cfc_intertwine {A B L : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * L = L * B) (f : ℝ → ℝ) : cfc f A * L = L * cfc f B := by
  let s := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues
  let q := Lagrange.interpolate s id f
  have hq {x : ℝ} (hx : x ∈ s) : f x = q.eval x :=
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx).symm
  have h₁ : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    apply cfc_congr
    rw [hA.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hq (by simp [s])
  have h₂ : cfc f B = Polynomial.aeval B q := by
    rw [← cfc_polynomial q B hB.isSelfAdjoint]
    apply cfc_congr
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hq (by simp [s])
  rw [h₁, h₂]
  have hp (n : ℕ) : A^n * L = L * B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
      one_mul, Algebra.mul_smul_comm, hp]

private def matrixRoot (A : Matrix I I ℂ) : Matrix I I ℂ := cfc Real.sqrt A
private def kernelProjection (A : Matrix I I ℂ) : Matrix I I ℂ := cfc (fun x : ℝ => if x = 0 then 1 else 0) A

private lemma root_psd {A : Matrix I I ℂ} (hA : A.PosSemidef) : (matrixRoot A).PosSemidef :=
  spectral_cfc_psd A hA.isHermitian _ fun _ => Real.sqrt_nonneg _

private lemma root_sq {A : Matrix I I ℂ} (hA : A.PosSemidef) : matrixRoot A * matrixRoot A = A := by
  unfold matrixRoot
  rw [spectral_cfc_mul hA.isHermitian]
  nth_rw 2 [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  apply cfc_congr
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

private lemma kernel_proj_psd {A : Matrix I I ℂ} (hA : A.IsHermitian) : (kernelProjection A).PosSemidef :=
  spectral_cfc_psd A hA _ fun _ => by split <;> norm_num

private lemma kernel_proj_sq {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    kernelProjection A * kernelProjection A = kernelProjection A := by
  unfold kernelProjection
  rw [spectral_cfc_mul hA]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> norm_num

private lemma mul_kernel_proj {A : Matrix I I ℂ} (hA : A.IsHermitian) : A * kernelProjection A = 0 := by
  calc
    _ = cfc (fun x : ℝ => x * (if x = 0 then 1 else 0)) A := by
      rw [← spectral_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    _ = 0 := by
      rw [← cfc_const_zero ℝ A]
      exact cfc_congr fun x _ => by split <;> simp_all

private lemma kernel_proj_fixed {A : Matrix I I ℂ} (hA : A.IsHermitian) {v : I → ℂ} (hv : A *ᵥ v = 0) :
    kernelProjection A *ᵥ v = v := by
  have hsplit : supportPower A (-1) * A + kernelProjection A = 1 := by
    have hmul : supportPower A (-1) * A = cfc (fun x : ℝ => (if x = 0 then 0 else x^(-1 : ℝ)) * x) A := by
      rw [← spectral_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    rw [hmul, kernelProjection, ← cfc_add A _ _ (spectral_cfc_cont hA _) (spectral_cfc_cont hA _),
      ← cfc_const_one ℝ A]
    apply cfc_congr
    intro x _
    dsimp only
    split_ifs with hx
    · simp [hx]
    · rw [Real.rpow_neg_one, inv_mul_cancel₀ hx, add_zero]
  have hv' := congrArg (fun M : Matrix I I ℂ => M *ᵥ v) hsplit
  simpa [add_mulVec, ← mulVec_mulVec, hv] using hv'

private lemma support_iff_kernel_proj {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) :
    SupportIncluded ρ σ ↔ kernelProjection σ * matrixRoot ρ = 0 := by
  have hr := (root_psd hρ).isHermitian.eq
  have hk := (kernel_proj_psd hσ).isHermitian.eq
  have hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker (matrixRoot ρ).mulVecLin := by
    have hh := Matrix.ker_mulVecLin_conjTranspose_mul_self (matrixRoot ρ)
    rwa [hr, root_sq hρ] at hh
  have hflip : kernelProjection σ * matrixRoot ρ = 0 ↔ matrixRoot ρ * kernelProjection σ = 0 := by
    constructor <;> intro h <;> simpa [Matrix.conjTranspose_mul, hr, hk] using congrArg Matrix.conjTranspose h
  rw [hflip]
  unfold SupportIncluded
  rw [hker]
  change (∀ v : I → ℂ, v ∈ LinearMap.ker σ.mulVecLin →
    v ∈ LinearMap.ker (matrixRoot ρ).mulVecLin) ↔ _
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h _ (by rw [Matrix.mulVec_mulVec, mul_kernel_proj hσ, Matrix.zero_mulVec])
  · intro h v hv
    rw [← kernel_proj_fixed hσ hv, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
private def diagonalWeight {B : Matrix I I ℂ} (hB : B.IsHermitian) (ρ : Matrix I I ℂ) (i : I) : ℝ :=
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  (Uᴴ * ρ * U) i i |>.re

private lemma diagonal_weight_nonneg {B ρ : Matrix I I ℂ} (hB : B.IsHermitian)
    (hρ : ρ.PosSemidef) (i : I) : 0 ≤ diagonalWeight hB ρ i :=
  (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same
    (hB.eigenvectorUnitary : Matrix I I ℂ)).diag_nonneg).1

private lemma trace_cfc {B : Matrix I I ℂ} (hB : B.IsHermitian)
    (ρ : Matrix I I ℂ) (f : ℝ → ℝ) :
    (ρ * cfc f B).trace.re = ∑ i, diagonalWeight hB ρ i * f (hB.eigenvalues i) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ))
  change (ρ * (U * D * Uᴴ)).trace.re = _
  have heq : ρ * (U * D * Uᴴ) = (ρ * U * D) * Uᴴ := by simp only [mul_assoc]
  rw [heq, Matrix.trace_mul_comm (ρ * U * D) Uᴴ,
    show Uᴴ * (ρ * U * D) = (Uᴴ * ρ * U) * D by simp only [mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal, diagonalWeight, U]
  simp [Complex.mul_re]

omit [DecidableEq I] in
private lemma trace_cont : Continuous (fun A : Matrix I I ℂ => A.trace.re) := by
  unfold Matrix.trace Matrix.diag
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_apply_apply i i)

private lemma logExt_coe {x : ℝ} (hx : 0 < x) :
    logExt (x : EReal) = (Real.logb 2 x : EReal) := by
  simp [logExt, not_le.mpr hx]

private lemma trace_prod_nonneg {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  calc
    0 ≤ ∑ i, diagonalWeight hB.isHermitian A i * hB.isHermitian.eigenvalues i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (diagonal_weight_nonneg hB.isHermitian hA i) (hB.eigenvalues_nonneg i)
    _ = (A * cfc (fun x : ℝ => x) B).trace.re := (trace_cfc hB.isHermitian A (fun x : ℝ => x)).symm
    _ = _ := by rw [cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]

private lemma traceProd_mono {W A B : Matrix I I ℂ} (hW : W.PosSemidef) (h : A ≤ B) :
    (W * A).trace.re ≤ (W * B).trace.re := by
  have hh := trace_prod_nonneg hW (Matrix.le_iff.mp h)
  simpa only [mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hh

omit [DecidableEq I] in
private lemma sandwich_mono {A B : Matrix I I ℂ} (R : Matrix I I ℂ) (h : A ≤ B) :
    Rᴴ * A * R ≤ Rᴴ * B * R := by
  apply Matrix.le_iff.mpr
  simpa only [mul_sub, sub_mul] using (Matrix.le_iff.mp h).conjTranspose_mul_mul_same R

private lemma spectrum_nonneg {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    spectrum ℝ A ⊆ Ici 0 := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_nonneg i

private lemma power_psd {A : Matrix I I ℂ} (hA : A.PosSemidef) (p : ℝ) :
    (supportPower A p).PosSemidef :=
  spectral_cfc_psd _ hA.isHermitian _ fun i => by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hA.eigenvalues_nonneg i) _

private lemma cfc_cont_of_cont {X : Type*} [TopologicalSpace X] {A : X → Matrix I I ℂ}
    (hA : Continuous A) (hp : ∀ x, (A x).PosSemidef) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) : Continuous (fun x => cfc f (A x)) := by
  have hc : Continuous (fun x : ℝ => f (max x 0)) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0
  have heq (x : X) : cfc f (A x) = cfc (fun t => f (max t 0)) (A x) :=
    cfc_congr fun t ht => by rw [max_eq_left (spectrum_nonneg (hp x) ht)]
  simp_rw [heq]
  rw [← continuousOn_univ] at hA ⊢
  exact ContinuousOn.cfc_of_mem_nhdsSet _ (s := univ) (by simp) hA
    (fun x _ => (hp x).isHermitian.isSelfAdjoint) hc.continuousOn

private lemma power_mul {A : Matrix I I ℂ} (hA : A.PosSemidef) (p q : ℝ) :
    supportPower A p * supportPower A q = supportPower A (p+q) := by
  unfold supportPower
  rw [spectral_cfc_mul hA.isHermitian]
  apply cfc_congr
  intro x hx
  have hx0 := spectrum_nonneg hA hx
  rcases (show 0 ≤ x from hx0).eq_or_lt with hz | hz
  · simp [← hz]
  · simp [hz.ne', Real.rpow_add hz]

private lemma power_one {A : Matrix I I ℂ} (hA : A.PosSemidef) : supportPower A 1 = A := by
  unfold supportPower
  conv_rhs => rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

private def renyiLog (a x : ℝ) : EReal := ((1 / (a - 1) : ℝ) : EReal) * logExt (x : EReal)

private lemma logExt_monotone_coe : Monotone (fun x : ℝ => logExt (x : EReal)) := by
  intro x y h
  change logExt (x : EReal) ≤ logExt (y : EReal)
  by_cases hx : 0 < x
  · rw [logExt_coe hx, logExt_coe (hx.trans_le h), EReal.coe_le_coe_iff]
    exact Real.logb_le_logb_of_le (by norm_num) hx h
  · simp [logExt, le_of_not_gt hx]

private lemma renyiLog_mono {a : ℝ} (ha : 1 < a) : Monotone (renyiLog a) := by
  intro x y h
  unfold renyiLog
  exact mul_le_mul_of_nonneg_left (logExt_monotone_coe h)
    (EReal.coe_nonneg.mpr (one_div_nonneg.mpr (sub_nonneg.mpr ha.le)))

private lemma renyiLog_anti {a : ℝ} (ha : a < 1) : Antitone (renyiLog a) := by
  intro x y h
  unfold renyiLog
  simpa only [mul_comm] using EReal.mul_le_mul_of_nonpos_right (logExt_monotone_coe h)
    (EReal.coe_nonpos.mpr (one_div_nonpos.mpr (sub_nonpos.mpr ha.le)))

private lemma trace_power_flip (X : Matrix I I ℂ) (p : ℝ) :
    (supportPower (X * Xᴴ) p).trace.re = (supportPower (Xᴴ * X) p).trace.re := by
  have hfactor {A : Matrix I I ℂ} (hA : A.PosSemidef) :
      supportPower A p = A * supportPower A (p-1) := by
    conv_rhs => arg 1; rw [← power_one hA]
    rw [power_mul hA, show (1 : ℝ) + (p-1) = p by ring]
  have hL := Matrix.posSemidef_self_mul_conjTranspose X
  have hR := Matrix.posSemidef_conjTranspose_mul_self X
  have hinter : supportPower (Xᴴ * X) (p-1) * Xᴴ = Xᴴ * supportPower (X * Xᴴ) (p-1) :=
    spectral_cfc_intertwine hR.isHermitian hL.isHermitian (mul_assoc _ _ _) _
  rw [hfactor hL, hfactor hR, mul_assoc X, ← hinter, ← mul_assoc X,
    Matrix.trace_mul_cycle, mul_assoc]

private lemma sand_trace_eq {ρ S : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hS : S.IsHermitian) (p : ℝ) :
    (supportPower (S * ρ * S) p).trace.re =
      (supportPower (matrixRoot ρ * (S * S) * matrixRoot ρ) p).trace.re := by
  let R := matrixRoot ρ
  let X := S * R
  have hX : Xᴴ = R * S := by
    simp [X, R, Matrix.conjTranspose_mul, (root_psd hρ).isHermitian.eq, hS.eq]
  have h₁ : X * Xᴴ = S * ρ * S := by
    rw [hX, ← root_sq hρ]
    dsimp only [X, R]
    noncomm_ring
  have h₂ : Xᴴ * X = R * (S * S) * R := by
    rw [hX]
    dsimp only [X]
    noncomm_ring
  rw [← h₁, trace_power_flip, h₂]

end MatrixLemmas

section ChannelLift

private lemma id_tensor_kraus {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq R]
    {m : ℕ} (K : Fin m → Matrix J I ℂ) (X : Op (R × I)) :
    idTensorSuperop (krausApply K) X =
      krausApply (fun k => Matrix.kronecker (1 : Op R) (K k)) X := by
  ext ⟨a,j⟩ ⟨b,j'⟩
  simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  let L := Matrix.kronecker (1 : Op R) (K k)
  have hleft (c : R) (i : I) : (L * X) (a,j) (c,i) = ∑ l, K k j l * X (a,l) (c,i) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [L, Matrix.one_apply, ite_mul, Finset.sum_ite_eq', eq_comm (a := a)]
  change ((K k * Matrix.of (fun i i' => X (a,i) (b,i'))) * (K k)ᴴ) j j' = (L * X * Lᴴ) (a,j) (b,j')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hleft, conjTranspose_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [L, Matrix.one_apply, apply_ite, eq_comm (a := b)]

private lemma tensor_cp_pos {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq R]
    {N : Superop I J} (hN : CP N) {X : Op (R × I)} (hX : X.PosSemidef) :
    (idTensorSuperop N X).PosSemidef := by
  obtain ⟨m, K, hK⟩ := hN
  rw [show N = krausApply K from funext hK, id_tensor_kraus]
  exact Matrix.posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same _

private lemma kraus_trace_eq {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    (K : R → Matrix J I ℂ) (X : Op I) :
    (krausApply K X).trace = (X * ∑ k, (K k)ᴴ * K k).trace := by
  simp only [krausApply, Matrix.trace_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_comm (K k * X) (K k)ᴴ, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((K k)ᴴ * K k) X]

private lemma lifted_kraus_sum {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    {m : ℕ} {K : Fin m → Matrix J I ℂ} (hK : IsKrausFamily K) :
    IsKrausFamily (fun k => Matrix.kronecker (1 : Op R) (K k)) := by
  unfold IsKrausFamily at hK ⊢
  rw [← Matrix.one_kronecker_one (m := R) (n := I) (α := ℂ)]
  change ∑ k, ((1 : Op R) ⊗ₖ K k)ᴴ * ((1 : Op R) ⊗ₖ K k) = (1 : Op R) ⊗ₖ (1 : Op I)
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [← Matrix.sum_apply, hK]

private lemma tensor_density {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    {N : Superop I J} (hN : IsChannel N) {X : Op (R × I)} (hX : IsDensityMatrix X) :
    IsDensityMatrix (idTensorSuperop N X) := by
  obtain ⟨m, K, hK, hN⟩ := hN
  constructor
  · exact tensor_cp_pos ⟨m,K,hN⟩ hX.1
  · rw [show N = krausApply K from funext hN, id_tensor_kraus, kraus_trace_eq,
      show ∑ k, (Matrix.kronecker (1 : Op R) (K k))ᴴ * (Matrix.kronecker (1 : Op R) (K k)) = 1 from lifted_kraus_sum hK,
      mul_one, hX.2]

private lemma tensor_trace_bounded {I J : Type} [Fintype I] [Fintype J]
    {M : Superop I J} (hM : CP M) : ∃ T : ℝ, 0 ≤ T ∧
      ∀ {R : Type} [Fintype R] (X : Op (R × I)), IsDensityMatrix X →
        (idTensorSuperop M X).trace.re ≤ T := by
  obtain ⟨m, K, hK⟩ := hM
  let A : Op I := ∑ k, (K k)ᴴ * K k
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self _
  let T := ∑ i, hA.isHermitian.eigenvalues i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i
  have hbound : A ≤ T • (1 : Op I) := by
    rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      ← show cfc (fun _ : ℝ => T) A = T • (1 : Op I) by rw [cfc_const T A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    exact (cfc_le_iff _ _ A continuousOn_id continuousOn_const hA.isHermitian.isSelfAdjoint).mpr
      (by rintro x hx; rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i,rfl⟩ := hx
          exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))
  refine ⟨T, hT, fun {R} _ X hX => ?_⟩
  have hlift : Matrix.kronecker (1 : Op R) A ≤ T • (1 : Op (R × I)) := by
    have h := (Matrix.PosSemidef.one (n := R) (R := ℂ)).kronecker (Matrix.le_iff.mp hbound)
    apply Matrix.le_iff.mpr
    convert h using 1
    ext p q
    simp [mul_sub, mul_comm, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  have hsum : (∑ k, (Matrix.kronecker (1 : Op R) (K k))ᴴ * (Matrix.kronecker (1 : Op R) (K k))) = Matrix.kronecker (1 : Op R) A := by
    change ∑ k, ((1 : Op R) ⊗ₖ K k)ᴴ * ((1 : Op R) ⊗ₖ K k) = (1 : Op R) ⊗ₖ A
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, A]
  rw [show M = krausApply K from funext hK, id_tensor_kraus, kraus_trace_eq, hsum]
  simpa only [Algebra.mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, hX.2, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] using traceProd_mono hX.1 hlift

end ChannelLift

section ChoiOrder
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
private lemma kraus_smul {R : Type} [Fintype R] (K : R → Matrix J I ℂ) (c : ℝ) (X : Op I) :
    krausApply K (c • X) = c • krausApply K X := by
  simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype J] in
private lemma choi_kraus {m : ℕ} (K : Fin m → Matrix J I ℂ) :
    choi (krausApply K) = ∑ k, vecMulVec (fun p : I × J => K k p.2 p.1)
      (star (fun p : I × J => K k p.2 p.1)) := by
  ext p q
  simp only [choi, krausApply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro i _ hi
    have hz : (K k * Matrix.single p.1 q.1 (1 : ℂ)) p.2 i = 0 := by
      apply Matrix.mul_single_apply_of_ne
      exact hi
    rw [hz, zero_mul]
  · simp

omit [Fintype J] in
private lemma fromChoi_kraus {m : ℕ} (K : Fin m → Matrix J I ℂ) :
    fromChoi (choi (krausApply K)) = krausApply K := by
  funext X
  ext b b'
  rw [choi_kraus]
  simp only [fromChoi, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    krausApply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (i : I) (j : I) => ∑ k : Fin m, X i j * (K k b i * star (K k b' j)))]
  calc
    _ = ∑ j : I, ∑ k : Fin m, ∑ i : I, X i j * (K k b i * star (K k b' j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm (f := fun (i : I) (k : Fin m) => X i j * (K k b i * star (K k b' j)))
    _ = ∑ k : Fin m, ∑ j : I, ∑ i : I, K k b i * X i j * star (K k b' j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

private lemma fromChoi_cp {D : Op (I × J)} (hD : D.PosSemidef) : CP (fromChoi D) := by
  let e := Fintype.equivFin (I × J)
  let R := matrixRoot D
  let K (k : Fin (Fintype.card (I × J))) : Matrix J I ℂ :=
    Matrix.of fun b a => R (a,b) (e.symm k)
  have hK : choi (krausApply K) = D := by
    rw [choi_kraus, ← root_sq hD]
    ext p q
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, K, Matrix.of_apply, Matrix.mul_apply]
    rw [← e.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact (root_psd hD).isHermitian.apply _ _
  exact ⟨_, K, fun X => congrFun (hK ▸ fromChoi_kraus K) X⟩

private lemma choi_cp_psd {M : Superop I J} (hM : CP M) : (choi M).PosSemidef := by
  obtain ⟨m,K,hK⟩ := hM
  rw [show M = krausApply K from funext hK, choi_kraus]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _

private lemma fromChoi_cp_eq {M : Superop I J} (hM : CP M) : fromChoi (choi M) = M := by
  obtain ⟨m,K,hK⟩ := hM
  rw [show M = krausApply K from funext hK, fromChoi_kraus]

private lemma lift_choi_le {N M : Superop I J} (hN : CP N) (hM : CP M) {c : ℝ}
    (h : choi N ≤ c • choi M) {R : Type} [Fintype R] {X : Op (R × I)}
    (hX : X.PosSemidef) : idTensorSuperop N X ≤ c • idTensorSuperop M X := by
  have hCP := fromChoi_cp (Matrix.le_iff.mp h)
  have hEq : fromChoi (c • choi M - choi N) = (fun Y => c • M Y - N Y) := by
    have hm := fromChoi_cp_eq hM
    have hn := fromChoi_cp_eq hN
    have heq : fromChoi (c • choi M - choi N) =
        (fun Y => c • fromChoi (choi M) Y - fromChoi (choi N) Y) := by
      funext Y
      ext b b'
      simp [fromChoi, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Complex.real_smul,
        mul_left_comm]
    rwa [hm, hn] at heq
  rw [hEq] at hCP
  apply Matrix.le_iff.mpr
  exact tensor_cp_pos hCP hX

private lemma support_of_le_smul {A : Type} [Fintype A] {P Q : Op A} {c : ℝ}
    (hP : P.PosSemidef) (h : P ≤ c • Q) : SupportIncluded P Q := by
  intro v hv
  have hQv : Q *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  apply LinearMap.mem_ker.mpr
  apply (hP.dotProduct_mulVec_zero_iff v).mp
  apply le_antisymm _ (hP.dotProduct_mulVec_nonneg v)
  have hh := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hQv, smul_zero, zero_sub,
    dotProduct_neg, neg_nonneg] at hh
  exact hh

private lemma support_bound {A : Type} [Fintype A] [Nonempty A] {P Q : Op A}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : SupportIncluded P Q) :
    ∃ c : ℝ, 0 < c ∧ P ≤ c • Q := by
  let K := kernelProjection Q
  let Z := 1 - K
  have hK : K.PosSemidef := kernel_proj_psd hQ.isHermitian
  have hZ : Z.IsHermitian := Matrix.isHermitian_one.sub hK.isHermitian
  have hKsq : K*K = K := kernel_proj_sq hQ.isHermitian
  have hZsq : Z*Z = Z := by simp [Z, mul_sub, sub_mul, hKsq]
  have hKP : K*P = 0 := by
    rw [← root_sq hP, ← mul_assoc, (support_iff_kernel_proj hP hQ.isHermitian).mp h, zero_mul]
  have hPK : P*K = 0 := by
    simpa only [conjTranspose_mul, hK.isHermitian.eq, hP.isHermitian.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hKP
  have hQK : Q*K = 0 := mul_kernel_proj hQ.isHermitian
  have hKQ : K*Q = 0 := by
    simpa only [conjTranspose_mul, hK.isHermitian.eq, hQ.isHermitian.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hQK
  have hQB : (Q+K).PosDef := by
    change (Q + cfc (fun x : ℝ => if x = 0 then 1 else 0) Q).PosDef
    nth_rw 1 [← cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint]
    rw [← cfc_add Q (fun x : ℝ => x) _ continuousOn_id
      (spectral_cfc_cont hQ.isHermitian _)]
    apply spectral_cfc_pd _ hQ.isHermitian
    intro i
    split_ifs with hi
    · simp [hi]
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hQ.eigenvalues_nonneg i) (Ne.symm hi)) le_rfl
  have hsp := (CFC.exists_pos_algebraMap_le_iff hQB.isHermitian.isSelfAdjoint).mpr
    (fun _ hx => hQB.isStrictlyPositive.spectrum_pos hx)
  obtain ⟨d,hd,hdQ⟩ := hsp
  have hBd := sandwich_mono Z hdQ
  rw [hZ.eq, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, hZsq] at hBd
  have hZQ : Z * (Q + K) * Z = Q := by simp [Z, mul_add, sub_mul, mul_sub, hKsq, hQK, hKQ]
  rw [hZQ] at hBd
  let b : ℝ := ‖P‖ + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hPnorm : P ≤ b • (1 : Op A) := by
    refine hP.isHermitian.isSelfAdjoint.le_algebraMap_norm_self.trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right (by dsimp [b]; linarith) (by positivity)
  have hPb := sandwich_mono Z hPnorm
  rw [hZ.eq, Matrix.mul_smul, mul_one, Matrix.smul_mul, hZsq,
    show Z*P*Z = P by simp [Z, sub_mul, mul_sub, hKP, hPK]] at hPb
  refine ⟨b/d, div_pos hb hd, hPb.trans ?_⟩
  have hs := smul_le_smul_of_nonneg_left hBd (div_nonneg hb.le hd.le)
  rwa [smul_smul, div_mul_cancel₀ b hd.ne'] at hs

end ChoiOrder

section ChannelLimit
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Nonempty I] [Nonempty J] in
private lemma cp_smul {M : Superop I J} (hM : CP M) (c : ℝ) (X : Op I) : M (c • X) = c • M X := by
  obtain ⟨m,K,hK⟩ := hM
  simp only [hK, kraus_smul]

private lemma support_submatrix_smul_iff {K L : Type} [Fintype K] [Fintype L]
    (P Q : Op L) (g : K ≃ L) {c : ℝ} (hc : c ≠ 0) :
    SupportIncluded (c • P.submatrix g g) (c • Q.submatrix g g) ↔ SupportIncluded P Q := by
  have hEq (D : Op L) (v : K → ℂ) :
      (c • D.submatrix g g) *ᵥ v = 0 ↔ D *ᵥ (v ∘ g.symm) = 0 := by
    rw [Matrix.smul_mulVec, Matrix.submatrix_mulVec_equiv, smul_eq_zero, or_iff_right hc]
    constructor
    · intro h
      funext j
      obtain ⟨i,rfl⟩ := g.surjective j
      exact congrFun h i
    · intro h
      rw [h]
      rfl
  simp only [SupportIncluded, SetLike.le_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h v hv
    have hcomp : (v ∘ g) ∘ g.symm = v := by
      funext i
      exact congrArg v (g.apply_symm_apply i)
    have hq : Q *ᵥ ((v ∘ g) ∘ g.symm) = 0 := by rwa [hcomp]
    have hp := (hEq P (v ∘ g)).mp (h ((hEq Q (v ∘ g)).mpr hq))
    rwa [hcomp] at hp
  · intro h v hv
    exact (hEq P v).mpr (h ((hEq Q v).mp hv))

omit [Nonempty J] in
private lemma choi_test_state {N M : Superop I J} (hN : CP N) (hM : CP M)
    (h : ¬ SupportIncluded (choi N) (choi M)) :
    ∃ (r : ℕ) (X : Op (Fin r × I)), IsDensityMatrix X ∧
      ¬ SupportIncluded (idTensorSuperop N X) (idTensorSuperop M X) := by
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let v : Fin d × I → ℂ := fun p => if e p.1 = p.2 then 1 else 0
  let c : ℝ := (d : ℝ)⁻¹
  let X : Op (Fin d × I) := c • vecMulVec v (star v)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := inv_pos.mpr hd
  have hX : IsDensityMatrix X := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul hc.le, ?_⟩
    have htrace : (vecMulVec v (star v)).trace = (d : ℂ) := by
      rw [Matrix.trace_vecMulVec, dotProduct, Fintype.sum_prod_type]
      simp [v]
    rw [show X.trace = c • (vecMulVec v (star v)).trace by exact Matrix.trace_smul _ _, htrace]
    rw [Complex.real_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    simp [c, hd.ne']
  let g : Fin d × J ≃ I × J := e.prodCongr (Equiv.refl J)
  have hMap (F : Superop I J) (hF : CP F) :
      idTensorSuperop F X = c • (choi F).submatrix g g := by
    ext p q
    have hBlock : (Matrix.of (fun i i' => X (p.1, i) (q.1, i'))) =
        c • Matrix.single (e p.1) (e q.1) (1 : ℂ) := by
      ext i i'
      simp only [Matrix.of_apply, X, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v,
        Complex.real_smul, Matrix.single]
      split_ifs <;> simp_all [eq_comm]
    change (F (Matrix.of (fun i i' => X (p.1, i) (q.1, i')))) p.2 q.2 = _
    rw [hBlock, cp_smul hF]
    rfl
  refine ⟨d,X,hX,?_⟩
  rw [hMap N hN, hMap M hM]
  exact fun hsub => h ((support_submatrix_smul_iff (choi N) (choi M) g hc.ne').mp hsub)

omit [Nonempty I] [Nonempty J] in
private lemma state_le_channel (D : Divergence) (N M : Superop I J) {r : ℕ}
    (X : {X : Op (Fin r × I) // IsDensityMatrix X}) :
    D (idTensorSuperop N X.1) (idTensorSuperop M X.1) ≤ channelD D N M := by
  unfold channelD
  exact le_iSup_of_le r (le_iSup (fun Y : {X : Op (Fin r × I) // IsDensityMatrix X} =>
    D (idTensorSuperop N Y.1) (idTensorSuperop M Y.1)) X)

end ChannelLimit

private lemma exp_remainder (y : ℝ) :
    Real.exp y ≤ 1 + y + y ^ 2 * Real.exp |y| := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (x₀ := 0) (n := 1) (Ne.symm hy) Real.contDiff_exp.contDiffOn
  have hd : derivWithin Real.exp (uIcc 0 y) 0 = 1 := by
    simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc (Ne.symm hy) 0 (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 y))
  have hz' : z ≤ |y| := by
    exact hz.2.le.trans (max_le (abs_nonneg _) (le_abs_self _))
  simp [taylorWithinEval_succ, iteratedDeriv_succ, Real.deriv_exp, hd] at h
  have hle := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz') (sq_nonneg y)
  nlinarith [Real.exp_pos (|y|), mul_nonneg (sq_nonneg y) (Real.exp_pos (|y|)).le]

private lemma exp_uniform {t : ℝ} (ht : |t| ≤ 1/2) (x : ℝ) :
    Real.exp (t*x) ≤ 1 + t*x + 8 * t^2 * (Real.exp x + Real.exp (-x)) := by
  have hx := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ |x| / 2)
  have hx' : x^2 ≤ 8 * Real.exp (|x|/2) := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hex : Real.exp |t*x| ≤ Real.exp (|x|/2) := by
    apply Real.exp_le_exp.mpr
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg x)]
  have hh : x^2 * Real.exp |t*x| ≤ 8 * (Real.exp x + Real.exp (-x)) := calc
    _ ≤ (8 * Real.exp (|x|/2)) * Real.exp (|x|/2) := by gcongr
    _ = 8 * Real.exp |x| := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
      gcongr
      rcases le_total 0 x with hp | hn
      · rw [abs_of_nonneg hp]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos hn]; linarith [Real.exp_pos x]
  calc
    _ ≤ 1 + t*x + (t*x)^2 * Real.exp |t*x| := exp_remainder _
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

section ScalarMoments
variable {K : Type} [Fintype K]

private def exponentialMoment (w x : K → ℝ) (t : ℝ) := ∑ i, w i * Real.exp (t * x i)

private lemma moment_pos {w x : K → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (t : ℝ) :
    0 < exponentialMoment w x t := by
  obtain ⟨i, hi, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
    (by rw [hs]; norm_num)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨i, hi, mul_pos (lt_of_le_of_ne (hw i) hwi.symm) (Real.exp_pos _)⟩

private lemma moment_derivative (w x : K → ℝ) :
    HasDerivAt (exponentialMoment w x) (∑ i, w i * x i) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (x i)).exp.const_mul (w i))

private lemma moment_bound {w x : K → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {C : ℝ} (hC : exponentialMoment w x 1 + exponentialMoment w x (-1) ≤ C)
    {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ 1/2) :
    Real.log (exponentialMoment w x t) / t ≤ (∑ i, w i * x i) + 8 * C * |t| := by
  let m := exponentialMoment w x
  let L := ∑ i, w i * x i
  have hC0 : 0 ≤ C := (add_nonneg (moment_pos hw hs 1).le (moment_pos hw hs (-1)).le).trans hC
  rcases lt_or_gt_of_ne ht with hn | hp
  · have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
      (p := fun i => t * x i) (fun i _ => hw i) hs (by simp)
    have hj' : Real.exp (t * L) ≤ m t := by
      have hsum : t * L = ∑ i, w i • (t * x i) := by
        simp only [L, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rwa [← hsum] at hj
    have hlog := Real.log_le_log (Real.exp_pos _) hj'
    rw [Real.log_exp] at hlog
    exact ((div_le_iff_of_neg hn).mpr (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · have hsum : m t ≤ 1 + t*L + 8*t^2*(m 1 + m (-1)) := by
      calc
        _ ≤ ∑ i, w i * (1 + t * x i + 8*t^2*(Real.exp (x i) + Real.exp (-x i))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_uniform ht' _) (hw i)
        _ = _ := by
          simp only [m, exponentialMoment, L, mul_add, Finset.sum_add_distrib, mul_one, hs,
            one_mul, neg_one_mul, Finset.mul_sum]
          have hterm : (∑ i, w i * (t * x i)) = ∑ i, t * (w i * x i) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [hterm]
          ring_nf
    have hlog := Real.log_le_sub_one_of_pos (moment_pos (x := x) hw hs t)
    apply (div_le_iff₀ hp).mpr
    rw [abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hC (show 0 ≤ 8*t^2 by positivity)]

end ScalarMoments

private lemma log_slope_ereal {q : ℝ → ℝ} {d : ℝ} (hq : HasDerivAt q d 1) (h1 : q 1 = 1) :
    Tendsto (fun a => renyiLog a (q a)) orderOne (𝓝 ((d / Real.log 2 : ℝ) : EReal)) := by
  have hd : HasDerivAt (fun a => Real.logb 2 (q a)) (d / Real.log 2) 1 := by
    simpa [Real.logb, Function.comp_def, h1] using
      (((Real.hasDerivAt_log (show q 1 ≠ 0 by simp [h1])).comp 1 hq).div_const (Real.log 2))
  have ht : Tendsto (slope (fun a => Real.logb 2 (q a)) 1) orderOne (𝓝 (d / Real.log 2)) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ hx => hx.2)
  have hpos : ∀ᶠ a in orderOne, 0 < q a := by
    apply (hq.continuousAt.tendsto.mono_left (show orderOne ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)).eventually
    rw [h1]; exact Ioi_mem_nhds zero_lt_one
  apply (EReal.tendsto_coe.mpr ht).congr'
  filter_upwards [hpos] with a ha
  rw [renyiLog, logExt_coe ha, ← EReal.coe_mul, slope_def_field, h1, Real.logb_one, sub_zero]
  congr 1
  ring

private lemma div_limit_atTop {b : ℝ} (hb : b < 0) :
    Tendsto (fun a : ℝ => b / (a - 1)) (𝓝[<] (1 : ℝ)) atTop := by
  have hs : Tendsto (fun a : ℝ => 1 - a) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun a : ℝ => 1-a) := by fun_prop
      simpa only [sub_self] using (hcont.continuousAt (x := 1)).tendsto.mono_left
        (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ))] with a ha
      exact sub_pos.mpr (show a < 1 from ha)
  have ht := Tendsto.const_mul_atTop (neg_pos.mpr hb) ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hs)
  apply ht.congr (fun a => ?_)
  change -b * (1-a)⁻¹ = b / (a-1)
  rw [div_eq_mul_inv, ← neg_sub, inv_neg, mul_neg, neg_mul, neg_neg]

private lemma renyiLog_tendsto_top {q : ℝ → ℝ} {L : ℝ} (hL : L < 1)
    (hq : Tendsto q (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    Tendsto (fun a => renyiLog a (q a)) (𝓝[<] (1 : ℝ)) (𝓝 (⊤ : EReal)) := by
  obtain ⟨c, hc, hc1⟩ := exists_between (max_lt_iff.mpr ⟨hL, zero_lt_one⟩)
  have hc0 := (le_max_right L 0).trans_lt hc
  have hb : Real.logb 2 c < 0 := Real.logb_neg (by norm_num) hc0 hc1
  have hnear := (tendsto_order.mp hq).2 c ((le_max_left L 0).trans_lt hc)
  have ht := EReal.tendsto_coe_atTop.comp (div_limit_atTop hb)
  apply tendsto_order.mpr
  refine ⟨fun v hv => ?_, fun _ h => (not_lt_of_ge le_top h).elim⟩
  filter_upwards [hnear, self_mem_nhdsWithin (s := Iio (1 : ℝ)), (tendsto_order.mp ht).1 v hv] with a ha ha1 hv'
  refine hv'.trans_le ?_
  have h₁ := renyiLog_anti ha1 ha.le
  rw [renyiLog, logExt_coe hc0, ← EReal.coe_mul] at h₁
  change ((Real.logb 2 c / (a-1) : ℝ) : EReal) ≤ _
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h₁

section SpectralDerivatives
variable {I : Type} [Fintype I] [DecidableEq I]

private def scalarPower (x a : ℝ) : ℝ := if x = 0 then 0 else x ^ a

private lemma scalarPower_convex {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ univ (scalarPower x) := by
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz, show scalarPower 0 = (fun _ => 0) by funext; simp [scalarPower]]
    exact (convexOn_const (c := (0 : ℝ)) (convex_univ : Convex ℝ (univ : Set ℝ)))
  · let L : ℝ →ₗ[ℝ] ℝ := LinearMap.lsmul ℝ ℝ (Real.log x)
    have hv := convexOn_exp.comp_affineMap L.toAffineMap
    rw [show scalarPower x = (fun a => Real.exp (Real.log x * a)) by
      funext a; simp [scalarPower, hp.ne', Real.rpow_def_of_pos hp]]
    simpa [Function.comp_def, L, smul_eq_mul] using hv

private lemma scalarPower_deriv {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    HasDerivAt (scalarPower x) (Real.log x * scalarPower x a) a := by
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz, show scalarPower 0 = (fun _ => 0) by funext; simp [scalarPower]]
    simpa using hasDerivAt_const a (0 : ℝ)
  · change HasDerivAt (fun b => if x = 0 then 0 else x ^ b) _ _
    simpa only [scalarPower, if_neg hp.ne', mul_comm (Real.log x)] using
      (Real.hasStrictDerivAt_const_rpow hp a).hasDerivAt

private lemma trace_spectral {A : Op I} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← mul_assoc]
  rw [Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal]
  simp

private lemma tracePower_deriv_fixed {A : Op I} (hA : A.PosSemidef) :
    HasDerivAt (fun a => (supportPower A a).trace.re)
      ((cfc (fun x : ℝ => x * Real.log x) A).trace.re) 1 := by
  simp_rw [supportPower, trace_spectral hA.isHermitian]
  apply HasDerivAt.fun_sum
  intro i _
  let x := hA.isHermitian.eigenvalues i
  change HasDerivAt (scalarPower x) (x * Real.log x) 1
  convert scalarPower_deriv (hA.eigenvalues_nonneg i) 1 using 1
  change x * Real.log x = Real.log x * scalarPower x 1
  by_cases hx : x = 0 <;> simp [scalarPower, hx, mul_comm]

private def tracePowerSlope (A : Op I) (a : ℝ) : ℝ :=
  ((supportPower A a).trace.re - A.trace.re) / (a - 1)

private lemma tracePowerSlope_mono {A : Op I} (hA : A.PosSemidef) {a b : ℝ}
    (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≤ b) : tracePowerSlope A a ≤ tracePowerSlope A b := by
  unfold tracePowerSlope
  have htrace (c : ℝ) : (supportPower A c).trace.re = ∑ i, scalarPower (hA.isHermitian.eigenvalues i) c :=
    trace_spectral hA.isHermitian _
  have href : A.trace.re = ∑ i, scalarPower (hA.isHermitian.eigenvalues i) 1 := by
    rw [← htrace, power_one hA]
  simp only [href, htrace, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  exact (scalarPower_convex (hA.eigenvalues_nonneg i)).secant_mono
    (mem_univ _) (mem_univ _) (mem_univ _) ha hb hab

private lemma continuous_tracePowerSlope {X : ℝ → Op I} (hX : ContinuousAt X 1)
    (hp : ∀ a, (X a).PosSemidef) {b : ℝ} (hb : 0 < b) :
    ContinuousAt (fun a => tracePowerSlope (X a) b) 1 := by
  have hpow : ContinuousAt (fun a => supportPower (X a) b) 1 := by
    let f : {A : Op I // A.PosSemidef} → Op I := fun A => cfc (fun x : ℝ => x ^ b) A.1
    have hf : Continuous f := cfc_cont_of_cont continuous_subtype_val (fun A => A.2) _
      (Real.continuous_rpow_const hb.le).continuousOn
    have hsub : ContinuousAt (fun a => (⟨X a, hp a⟩ : {A : Op I // A.PosSemidef})) 1 :=
      tendsto_subtype_rng.mpr hX
    have h := hf.continuousAt.comp hsub
    convert h using 1
    funext a
    unfold f supportPower
    exact cfc_congr fun x _ => by
      by_cases hx : x = 0 <;> simp [hx, Real.zero_rpow hb.ne']
  exact ((trace_cont.continuousAt.comp hpow).sub (trace_cont.continuousAt.comp hX)).div_const _

private lemma tracePowerSlope_tendsto {X : ℝ → Op I} (hX : ContinuousAt X 1)
    (hp : ∀ a, (X a).PosSemidef) :
    Tendsto (fun a => tracePowerSlope (X a) a) (𝓝[≠] (1 : ℝ))
      (𝓝 ((cfc (fun x : ℝ => x * Real.log x) (X 1)).trace.re)) := by
  let L := (cfc (fun x : ℝ => x * Real.log x) (X 1)).trace.re
  have ht : Tendsto (tracePowerSlope (X 1)) (𝓝[≠] (1 : ℝ)) (𝓝 L) := by
    convert (tracePower_deriv_fixed (hp 1)).tendsto_slope using 1
    funext a
    rw [tracePowerSlope, slope_def_field, power_one (hp 1)]
  have hne : ∀ᶠ a : ℝ in 𝓝[≠] (1 : ℝ), a ≠ 1 := self_mem_nhdsWithin
  have hcont {b : ℝ} (hb : 0 < b) : Tendsto (fun a => tracePowerSlope (X a) b)
      (𝓝[≠] (1 : ℝ)) (𝓝 (tracePowerSlope (X 1) b)) :=
    (continuous_tracePowerSlope hX hp hb).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have he := ((tendsto_order.mp (ht.mono_left (nhdsLT_le_nhdsNE 1))).1 v hv).and
      ((show ∀ᶠ b : ℝ in 𝓝[<] 1, b < 1 from self_mem_nhdsWithin).and
        (show ∀ᶠ b : ℝ in 𝓝[<] 1, 0 < b from
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)))
    obtain ⟨b, hvb, hb1, hb0⟩ := he.exists
    have hba : ∀ᶠ a : ℝ in 𝓝[≠] (1 : ℝ), b < a := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb1)
    filter_upwards [(tendsto_order.mp (hcont hb0)).1 v hvb, hba, hne] with a ha hab ha1
    exact ha.trans_le (tracePowerSlope_mono (hp a) (ne_of_lt hb1) ha1 hab.le)
  · have he := ((tendsto_order.mp (ht.mono_left (nhdsGT_le_nhdsNE 1))).2 v hv).and
      (show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin)
    obtain ⟨b, hbv, hb⟩ := he.exists
    have hb1 : 1 < b := hb
    have hab : ∀ᶠ a : ℝ in 𝓝[≠] (1 : ℝ), a < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb1)
    filter_upwards [(tendsto_order.mp (hcont (zero_lt_one.trans hb1))).2 v hbv, hab, hne] with a ha hab ha1
    exact (tracePowerSlope_mono (hp a) ha1 hb1.ne' hab.le).trans_lt ha

private lemma spectralPower_deriv_fixed_trace {A B : Op I} (hB : B.PosSemidef)
    {t : ℝ → ℝ} {r t' : ℝ} (ht : HasDerivAt t t' r) :
    HasDerivAt (fun a => (A * supportPower B (t a)).trace.re)
      (∑ i, diagonalWeight hB.isHermitian A i * (Real.log (hB.isHermitian.eigenvalues i) *
        scalarPower (hB.isHermitian.eigenvalues i) (t r) * t')) r := by
  simp_rw [supportPower, trace_cfc hB.isHermitian]
  apply HasDerivAt.fun_sum
  intro i _
  exact (((scalarPower_deriv (hB.eigenvalues_nonneg i) (t r)).comp r ht).const_mul _)

private lemma power_zero {B : Op I} (hB : B.PosSemidef) :
    supportPower B 0 = 1 - kernelProjection B := by
  unfold supportPower kernelProjection
  rw [← cfc_const_one ℝ B, ← cfc_sub (fun _ : ℝ => (1 : ℝ))
    (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) B continuousOn_const (spectral_cfc_cont hB.isHermitian _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

private lemma support_trace_lt_one {A B : Op I} (hA : IsDensityMatrix A)
    (hB : B.PosSemidef) (hmiss : ¬SupportIncluded A B) :
    (A * supportPower B 0).trace.re < 1 := by
  let K := kernelProjection B
  let R := matrixRoot A
  have hKh := (kernel_proj_psd hB.isHermitian).isHermitian.eq
  have hRh := (root_psd hA.1).isHermitian.eq
  have htr : (A*K).trace.re = ((K*R)ᴴ * (K*R)).trace.re := by
    congr 1
    rw [Matrix.conjTranspose_mul, hRh, hKh, ← mul_assoc (R*K), mul_assoc R K K,
      kernel_proj_sq hB.isHermitian, Matrix.trace_mul_cycle, root_sq hA.1]
  have hnonzero : K*R ≠ 0 := fun hz => hmiss ((support_iff_kernel_proj hA.1 hB.isHermitian).mpr hz)
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (K*R)
  have htrpos : 0 < (A*K).trace.re := by
    rw [htr]
    exact (Complex.pos_iff.mp (lt_of_le_of_ne hpos.trace_nonneg
      (Ne.symm (hpos.trace_eq_zero_iff.not.mpr (Matrix.conjTranspose_mul_self_eq_zero.not.mpr hnonzero))))).1
  rw [power_zero hB, mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, hA.2, Complex.one_re]
  linarith

private lemma proj_compress_supported {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : SupportIncluded A B) : supportPower B 0 * A * supportPower B 0 = A := by
  have hKA : kernelProjection B * A = 0 := by
    rw [← root_sq hA, ← mul_assoc, (support_iff_kernel_proj hA hB.isHermitian).mp hs, zero_mul]
  have hAK : A * kernelProjection B = 0 := by
    simpa only [Matrix.conjTranspose_mul, hA.isHermitian.eq,
      (kernel_proj_psd hB.isHermitian).isHermitian.eq, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hKA
  simp [power_zero hB, mul_sub, sub_mul, hKA, hAK]

end SpectralDerivatives

section StateLimits
variable {I : Type} [Fintype I] [DecidableEq I]

private def sandTrace (A B : Op I) (a : ℝ) : ℝ :=
  let S := supportPower B ((1-a)/(2*a))
  (supportPower (S*A*S) a).trace.re

private def petzTrace (A B : Op I) (a : ℝ) : ℝ :=
  (supportPower A a * supportPower B (1-a)).trace.re

private def entropyNumerator (A B : Op I) : ℝ :=
  (cfc (fun x : ℝ => x * Real.log x) A).trace.re - (A * cfc Real.log B).trace.re

private lemma relativeD_supported {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : SupportIncluded A B) : relativeD A B = ((entropyNumerator A B / Real.log 2 : ℝ) : EReal) := by
  unfold relativeD entropyNumerator
  rw [if_pos hs, Matrix.trace_sub, Complex.sub_re, sub_div]
  have h (X : Op I) (hX : X.IsHermitian) (f : ℝ → ℝ) :
      cfc (fun x => f x / Real.log 2) X = (Real.log 2)⁻¹ • cfc f X := by
    simp_rw [div_eq_inv_mul]
    exact cfc_const_mul _ _ X (spectral_cfc_cont hX _)
  rw [show (fun x : ℝ => x * Real.logb 2 x) = (fun x : ℝ => (x * Real.log x) / Real.log 2) by
      funext x; simp [Real.logb, mul_div_assoc],
    show Real.logb 2 = (fun x : ℝ => Real.log x / Real.log 2) from rfl,
    h _ hA.isHermitian, h _ hB.isHermitian, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.smul_re, smul_eq_mul, div_eq_inv_mul]

private lemma hasDerivAt_sandTrace {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    HasDerivAt (sandTrace A B)
      ((cfc (fun x : ℝ => x * Real.log x) (supportPower B 0 * A * supportPower B 0)).trace.re -
        (A * cfc Real.log B).trace.re) 1 := by
  let S (a : ℝ) := supportPower B ((1-a)/(2*a))
  let X (a : ℝ) := S a * A * S a
  have hS (a : ℝ) : (S a).PosSemidef := power_psd hB _
  have hX (a : ℝ) : (X a).PosSemidef := by
    simpa only [X, (hS a).isHermitian.eq] using hA.mul_mul_conjTranspose_same (S a)
  let e : ℝ → ℝ := fun a => (1-a)/(2*a)
  have hcont : ContinuousAt X 1 := by
    have he : ContinuousAt e 1 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num
    have hPower : Continuous (fun t => supportPower B t) := by
      rw [show (fun t => supportPower B t) = fun t =>
          Unitary.conjStarAlgAut ℝ (Op I) hB.isHermitian.eigenvectorUnitary
            (Matrix.diagonal fun i => (scalarPower (hB.isHermitian.eigenvalues i) t : ℂ)) by
        funext t
        unfold supportPower
        rw [hB.isHermitian.cfc_eq, Matrix.IsHermitian.cfc]
        rfl]
      have hd : Continuous (fun t : ℝ => Matrix.diagonal fun i => (scalarPower (hB.isHermitian.eigenvalues i) t : ℂ)) := by
        apply continuous_matrix
        intro i j
        by_cases hij : i = j
        · subst j
          simp only [Matrix.diagonal_apply_eq]
          exact Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun t =>
            (scalarPower_deriv (hB.eigenvalues_nonneg i) t).continuousAt)
        · simp only [Matrix.diagonal_apply_ne _ hij]
          exact continuous_const
      simp only [Unitary.conjStarAlgAut_apply]
      exact (continuous_const.mul hd).mul continuous_const
    have hS' := hPower.continuousAt.comp he
    exact (hS'.mul continuousAt_const).mul hS'
  have hq : HasDerivAt (fun a => (X a).trace.re) (-(A * cfc Real.log B).trace.re) 1 := by
    have he : HasDerivAt (fun a : ℝ => (1-a)/a) (-1) 1 := by
      have h := ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).fun_div
        (hasDerivAt_id (1 : ℝ)) (by exact one_ne_zero)
      norm_num [id] at h
      exact h
    have h := spectralPower_deriv_fixed_trace (A := A) hB he
    have hder : ∑ i, diagonalWeight hB.isHermitian A i *
        (Real.log (hB.isHermitian.eigenvalues i) * scalarPower (hB.isHermitian.eigenvalues i) ((1-1)/1) * (-1)) =
          -(A * cfc Real.log B).trace.re := by
      rw [trace_cfc hB.isHermitian, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : hB.isHermitian.eigenvalues i = 0 <;> simp [scalarPower, hi]
    rw [hder] at h
    convert h using 1
    funext a
    change (S a * A * S a).trace.re = _
    rw [Matrix.trace_mul_comm (S a * A), ← mul_assoc, Matrix.trace_mul_comm _ A, show S a * S a = supportPower B ((1-a)/a) by
      unfold S; rw [power_mul hB]; congr 1; ring]
  have hpow := tracePowerSlope_tendsto hcont hX
  have hpoly : HasDerivAt (fun a => (supportPower (X a) a).trace.re - (X a).trace.re)
      ((cfc (fun x : ℝ => x * Real.log x) (X 1)).trace.re) 1 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    convert hpow using 1
    funext a
    rw [tracePowerSlope, slope_def_field, power_one (hX 1), sub_self, sub_zero]
  have hsum := hpoly.add hq
  have hfun : (fun a => (supportPower (X a) a).trace.re - (X a).trace.re) + (fun a => (X a).trace.re) =
      sandTrace A B := by
    funext a; simp [sandTrace, X, S]
  rw [hfun, ← sub_eq_add_neg] at hsum
  simpa only [X, S, sub_self, zero_div] using hsum

private lemma sandTrace_one {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sandTrace A B 1 = (A * supportPower B 0).trace.re := by
  have hP := power_psd hB 0
  simp only [sandTrace, sub_self, zero_div]
  rw [power_one (by simpa only [hP.isHermitian.eq] using hA.mul_mul_conjTranspose_same (supportPower B 0)),
    Matrix.trace_mul_comm (supportPower B 0 * A), ← mul_assoc, power_mul hB, zero_add, Matrix.trace_mul_comm _ A]

private lemma renyi_of_state_trace {D : ℝ → Divergence} {q : ℝ → ℝ} {A B : Op I}
    (hformula : ∀ a, D a A B = if 1 < a ∧ ¬SupportIncluded A B then ⊤ else renyiLog a (q a))
    {d : ℝ} (hd : HasDerivAt q d 1) (hval : q 1 = (A * supportPower B 0).trace.re)
    (hA : IsDensityMatrix A) (hB : B.PosSemidef)
    (hderiv : SupportIncluded A B → d = entropyNumerator A B) :
    Tendsto (fun a => D a A B) orderOne (𝓝 (relativeD A B)) := by
  by_cases hs : SupportIncluded A B
  · rw [relativeD_supported hA.1 hB hs, ← hderiv hs]
    have h1 : q 1 = 1 := by
      rw [hval, ← show (supportPower B 0 * A * supportPower B 0).trace.re = (A * supportPower B 0).trace.re by
        rw [Matrix.trace_mul_comm (supportPower B 0 * A), ← mul_assoc, power_mul hB, zero_add, Matrix.trace_mul_comm _ A],
        proj_compress_supported hA.1 hB hs, hA.2, Complex.one_re]
    exact (log_slope_ereal hd h1).congr (fun a => by rw [hformula, if_neg (by simp [hs])])
  · have hrel : relativeD A B = ⊤ := by simp [relativeD, hs]
    rw [hrel]
    apply Tendsto.mono_left _ (show orderOne ≤ 𝓝[≠] (1 : ℝ) from nhdsWithin_mono _ fun _ hx => hx.2)
    rw [← nhdsLT_sup_nhdsGT]
    apply tendsto_sup.mpr
    constructor
    · have ht := renyiLog_tendsto_top (hval.trans_lt (support_trace_lt_one hA hB hs))
        (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ))] with a ha
      rw [hformula, if_neg (fun h => (not_lt_of_ge (show a < 1 from ha).le) h.1)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with a ha
      rw [hformula, if_pos ⟨ha,hs⟩]

private lemma sand_state_limit {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef) :
    Tendsto (fun a => sandwichedD a A B) orderOne (𝓝 (relativeD A B)) := by
  apply renyi_of_state_trace (D := sandwichedD) (q := sandTrace A B) (fun _ => rfl)
    (hasDerivAt_sandTrace hA.1 hB) (sandTrace_one hA.1 hB) hA hB
  intro hs
  rw [proj_compress_supported hA.1 hB hs]
  rfl

end StateLimits

section PetzMoments
variable {I : Type} [Fintype I] [DecidableEq I]

private def spectralOverlap {A B : Op I} (hA : A.IsHermitian) (hB : B.IsHermitian) (p : I × I) : ℝ :=
  Complex.normSq (((hB.eigenvectorUnitary : Op I)ᴴ * (hA.eigenvectorUnitary : Op I)) p.1 p.2)

private lemma trace_cfc_product {A B : Op I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace.re =
      ∑ p : I × I, spectralOverlap hA hB p * f (hA.eigenvalues p.2) * g (hB.eigenvalues p.1) := by
  rw [trace_cfc hB, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  change diagonalWeight hB (cfc f A) j * g (hB.eigenvalues j) =
    ∑ i, (spectralOverlap hA hB (j,i) * f (hA.eigenvalues i)) * g (hB.eigenvalues j)
  rw [← Finset.sum_mul]
  congr 1
  rw [diagonalWeight, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Op I := hA.eigenvectorUnitary
  let V : Op I := hB.eigenvectorUnitary
  let D : Op I := Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))
  change ((Vᴴ * (U * D * Uᴴ) * V) j j).re = _
  rw [show Vᴴ * (U * D * Uᴴ) * V = (Vᴴ * U) * D * (Vᴴ * U)ᴴ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; noncomm_ring]
  rw [Matrix.mul_apply]
  simp only [D, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, spectralOverlap, U, V]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private def petzWeight {A B : Op I} (hA : A.IsHermitian) (hB : B.IsHermitian) (p : I × I) : ℝ :=
  if hB.eigenvalues p.1 = 0 then 0 else spectralOverlap hA hB p * hA.eigenvalues p.2

private def logRatio {A B : Op I} (hA : A.IsHermitian) (hB : B.IsHermitian) (p : I × I) : ℝ :=
  Real.log (hA.eigenvalues p.2) - Real.log (hB.eigenvalues p.1)

private lemma petzWeight_nonneg {A B : Op I} (hA : A.PosSemidef) (hB : B.IsHermitian) (p : I × I) :
    0 ≤ petzWeight hA.isHermitian hB p := by
  unfold petzWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Complex.normSq_nonneg _) (hA.eigenvalues_nonneg _)

private lemma petzTrace_moment {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) :
    petzTrace A B (1+t) = exponentialMoment (petzWeight hA.isHermitian hB.isHermitian)
      (logRatio hA.isHermitian hB.isHermitian) t := by
  rw [petzTrace, show (1 : ℝ) - (1+t) = -t by ring]
  simp only [supportPower, trace_cfc_product hA.isHermitian hB.isHermitian, exponentialMoment]
  apply Finset.sum_congr rfl
  intro p _
  let x := hA.isHermitian.eigenvalues p.2
  let y := hB.isHermitian.eigenvalues p.1
  let w := spectralOverlap hA.isHermitian hB.isHermitian p
  change w * scalarPower x (1+t) * scalarPower y (-t) =
    (if y = 0 then 0 else w*x) * Real.exp (t*(Real.log x - Real.log y))
  by_cases hx : x = 0
  · by_cases hy : y = 0 <;> simp [scalarPower, hx, hy]
  by_cases hy : y = 0
  · simp [scalarPower, hy]
  have hx' : 0 < x := lt_of_le_of_ne (hA.eigenvalues_nonneg p.2) (Ne.symm hx)
  have hy' : 0 < y := lt_of_le_of_ne (hB.eigenvalues_nonneg p.1) (Ne.symm hy)
  simp only [scalarPower, if_neg hx, if_neg hy]
  rw [Real.rpow_add hx', Real.rpow_one, Real.rpow_def_of_pos hx' t, Real.rpow_def_of_pos hy' (-t)]
  rw [show t*(Real.log x - Real.log y) = Real.log x*t + Real.log y*(-t) by ring, Real.exp_add]
  ring

private lemma petzTrace_one {A B : Op I} (hA : A.PosSemidef) :
    petzTrace A B 1 = (A*supportPower B 0).trace.re := by
  simp [petzTrace, power_one hA]

private lemma petzWeight_sum {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef)
    (hs : SupportIncluded A B) : ∑ i, petzWeight hA.1.isHermitian hB.isHermitian i = 1 := by
  have h := petzTrace_moment hA.1 hB 0
  rw [add_zero, petzTrace_one hA.1, ← show (supportPower B 0 * A * supportPower B 0).trace.re = (A * supportPower B 0).trace.re by
    rw [Matrix.trace_mul_comm (supportPower B 0 * A), ← mul_assoc, power_mul hB, zero_add, Matrix.trace_mul_comm _ A],
    proj_compress_supported hA.1 hB hs] at h
  have h1 : A.trace.re = 1 := by rw [hA.2, Complex.one_re]
  simpa [exponentialMoment] using h.symm.trans h1

private lemma petz_moment_mean {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : SupportIncluded A B) :
    ∑ i, petzWeight hA.isHermitian hB.isHermitian i * logRatio hA.isHermitian hB.isHermitian i =
      entropyNumerator A B := by
  let P := supportPower B 0
  have hPA : P*A = A := by
    unfold P
    rw [power_zero hB, sub_mul, one_mul, ← root_sq hA, ← mul_assoc,
      (support_iff_kernel_proj hA hB.isHermitian).mp hs, zero_mul, sub_zero]
  have hlog : (cfc (fun x : ℝ => x * Real.log x) A * P).trace.re =
      (cfc (fun x : ℝ => x * Real.log x) A).trace.re := by
    rw [← spectral_cfc_mul hA.isHermitian, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Matrix.trace_mul_cycle, hPA]
  rw [entropyNumerator, ← hlog]
  conv_rhs => rhs; arg 1; arg 1; arg 1; rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  simp only [P, supportPower, trace_cfc_product hA.isHermitian hB.isHermitian, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold petzWeight logRatio
  by_cases hb : hB.isHermitian.eigenvalues p.1 = 0
  · simp [hb]
  · simp only [hb, if_false, Real.rpow_eq_pow, Real.rpow_zero]; ring

private lemma petzTrace_hasDerivAt {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    HasDerivAt (petzTrace A B)
      (∑ i, petzWeight hA.isHermitian hB.isHermitian i * logRatio hA.isHermitian hB.isHermitian i) 1 := by
  have hs : HasDerivAt (fun a : ℝ => a-1) 1 1 :=
    (hasDerivAt_id (1 : ℝ)).sub_const 1
  have h₀ := moment_derivative (petzWeight hA.isHermitian hB.isHermitian) (logRatio hA.isHermitian hB.isHermitian)
  have h := h₀.comp_of_eq 1 hs (by norm_num)
  rw [mul_one] at h
  have hf : petzTrace A B = exponentialMoment (petzWeight hA.isHermitian hB.isHermitian)
      (logRatio hA.isHermitian hB.isHermitian) ∘ (fun a : ℝ => a-1) := by
    funext a
    change petzTrace A B a = exponentialMoment _ _ (a-1)
    conv_lhs => rw [show a = 1+(a-1) by ring]
    exact petzTrace_moment hA hB _
  rw [hf]
  exact h

private lemma petz_state_limit {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef) :
    Tendsto (fun a => petzD a A B) orderOne (𝓝 (relativeD A B)) := by
  apply renyi_of_state_trace (D := petzD) (q := petzTrace A B) (fun _ => rfl)
    (petzTrace_hasDerivAt hA.1 hB) (petzTrace_one hA.1) hA hB
  exact petz_moment_mean hA.1 hB

end PetzMoments

/-! The reverse trace comparison below one. The number of spectral blocks of a
    tensor power grows polynomially, so the compression loss disappears. -/
namespace ReverseTraceComparison

open QAlgorithms.Papers.Independent.Dependency50.P28 (tr)
open QAlgorithms.Papers.Independent.Information100.P60 (Mat copies)

variable {I K : Type} [Fintype I] [DecidableEq I]

private def diag (a : I → ℝ) : Mat I := diagonal fun i => (a i : ℂ)

private def conjU (U : unitaryGroup I ℂ) (X : Mat I) : Mat I :=
  Unitary.conjStarAlgAut ℝ (Mat I) U X

private lemma conjU_eq (U : unitaryGroup I ℂ) (X : Mat I) :
    conjU U X = (U : Mat I) * X * (U : Mat I)ᴴ := rfl

private lemma conjU_mul (U : unitaryGroup I ℂ) (X Y : Mat I) :
    conjU U (X * Y) = conjU U X * conjU U Y := map_mul (Unitary.conjStarAlgAut ℝ _ U) _ _

private lemma conjU_psd (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (conjU U X).PosSemidef := by
  rw [conjU_eq]
  exact hX.mul_mul_conjTranspose_same _

private lemma tr_conjU (U : unitaryGroup I ℂ) (X : Mat I) : tr (conjU U X) = tr X := by
  rw [tr, tr, conjU_eq, Matrix.trace_mul_comm, ← mul_assoc]
  change ((star (U : Mat I) * (U : Mat I)) * X).trace.re = _
  rw [Unitary.coe_star_mul_self, one_mul]

omit [DecidableEq I] in
private lemma tr_eq_sum (X : Mat I) : tr X = ∑ i, (X i i).re := by
  change (∑ i, X i i).re = _
  exact map_sum Complex.reCLM _ _

private lemma tr_diag (a : I → ℝ) : tr (diag a) = ∑ i, a i := by
  simp [tr_eq_sum, diag]

omit [Fintype I] in
private lemma psd_diag (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : (diag a).PosSemidef := by
  rw [diag, Matrix.posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (ha i)

private lemma spectral {X : Mat I} (hX : X.PosSemidef) :
    X = conjU hX.1.eigenvectorUnitary (diag hX.1.eigenvalues) := by
  exact hX.1.spectral_theorem

private lemma cfc_conjU (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef)
    (f : ℝ → ℝ) : cfc f (conjU U X) = conjU U (cfc f X) := by
  let F := (Unitary.conjStarAlgAut ℝ (Mat I) U).toStarAlgHom
  exact (F.map_cfc f X ((Set.toFinite _).continuousOn _) (by
    change Continuous F.toAlgHom.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional _) hX.1.isSelfAdjoint
    (conjU_psd U hX).1.isSelfAdjoint).symm

private def diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I where
  toFun := diag
  map_one' := by simp [diag, ← Matrix.diagonal_one]
  map_mul' a b := by simp [diag, Matrix.diagonal_mul_diagonal, Pi.mul_apply]
  map_zero' := by simp [diag]
  map_add' a b := by simp [diag, ← Matrix.diagonal_add, Pi.add_apply]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [diag, Matrix.diagonal, Matrix.algebraMap_matrix_apply, h]
  map_star' a := by simp [diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_apply]

private lemma cfc_diag (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diag a) = diag (fun i => f (a i)) := by
  let A := diag a
  have hA : IsSelfAdjoint A := by
    simp [A, IsSelfAdjoint, diag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have ha (i : I) : a i ∈ spectrum ℝ A := by
    apply spectrum.of_algebraMap_mem ℂ
    change (a i : ℂ) ∈ spectrum ℂ (diagonal fun j => (a j : ℂ))
    rw [spectrum_diagonal]
    exact ⟨i, rfl⟩
  let ev : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f ⟨a i, ha i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let F : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Mat I := diagHom.comp ev
  have hF : Continuous F := by
    change Continuous (fun f : C(spectrum ℝ A, ℝ) => diag (fun i => f ⟨a i, ha i⟩))
    have hdiag : Continuous (diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I) := by
      change Continuous (diagHom (I := I)).toAlgHom.toLinearMap
      exact LinearMap.continuous_of_finiteDimensional _
    exact hdiag.comp (continuous_pi fun i => continuous_eval_const (⟨a i, ha i⟩ : spectrum ℝ A))
  rw [cfc_apply f A hA ((Set.toFinite _).continuousOn _),
    cfcHom_eq_of_continuous_of_map_id hA F hF rfl]
  rfl

private def mpow (X : Mat I) (r : ℝ) : Mat I := cfc (fun x : ℝ => x ^ r) X

private lemma supportPower_eq (X : Mat I) {r : ℝ} (hr : 0 < r) :
    supportPower X r = mpow X r := by
  unfold supportPower mpow
  congr 1
  funext x
  by_cases hx : x = 0 <;> simp [hx, Real.zero_rpow hr.ne']

private lemma mpow_diag (a : I → ℝ) (r : ℝ) :
    mpow (diag a) r = diag (fun i => a i ^ r) := cfc_diag _ _

private lemma mpow_conjU (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) (r : ℝ) :
    mpow (conjU U X) r = conjU U (mpow X r) := cfc_conjU U hX _

private lemma mpow_psd {X : Mat I} (hX : X.PosSemidef) (r : ℝ) :
    (mpow X r).PosSemidef := by
  rw [spectral hX, mpow_conjU _ (psd_diag _ hX.eigenvalues_nonneg), mpow_diag]
  exact conjU_psd _ (psd_diag _ fun i => Real.rpow_nonneg (hX.eigenvalues_nonneg i) _)

private lemma diag_mul_diag (a b : I → ℝ) : diag a * diag b = diag (fun i => a i * b i) := by
  simp [diag, Matrix.diagonal_mul_diagonal]

omit [DecidableEq I] in
private lemma tr_nonneg {X : Mat I} (hX : X.PosSemidef) : 0 ≤ tr X := by
  rw [tr_eq_sum]
  exact Finset.sum_nonneg fun i _ => Complex.re_le_re (hX.diag_nonneg (i := i))

private lemma re_diag_conj (U : unitaryGroup I ℂ) (a : I → ℝ) (i : I) :
    (conjU U (diag a) i i).re = ∑ j, ‖(U : Mat I) i j‖ ^ 2 * a j := by
  rw [conjU_eq]
  rw [Matrix.mul_apply]
  simp only [diag, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    show (fun z : ℂ => z.re) = Complex.reCLM from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((U : Mat I) i j * (a j : ℂ)) * star ((U : Mat I) i j)).re = _
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma row_weights_sum (U : unitaryGroup I ℂ) (i : I) :
    (∑ j, ‖(U : Mat I) i j‖ ^ 2) = 1 := by
  have h := re_diag_conj U (fun _ => 1) i
  have hdiag : diag (fun _ : I => 1) = 1 := by simp [diag, ← Matrix.diagonal_one]
  simpa [hdiag, conjU, Matrix.one_apply] using h.symm

private lemma diag_le_rpow {X : Mat I} (hX : X.PosSemidef) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (i : I) :
    (mpow X r i i).re ≤ (X i i).re ^ r := by
  let U := hX.1.eigenvectorUnitary
  rw [spectral hX, mpow_conjU _ (psd_diag _ hX.eigenvalues_nonneg), mpow_diag,
    re_diag_conj, re_diag_conj]
  exact (concaveOn_rpow hr.1 hr.2).le_map_sum (fun j _ => sq_nonneg _) (row_weights_sum U i)
    (fun j _ => hX.eigenvalues_nonneg j)

omit [DecidableEq I] in
private lemma psd_sandwich {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B * A).PosSemidef := by
  simpa only [hA.1.eq] using hB.mul_mul_conjTranspose_same A

private lemma coe_star_unitary (U : unitaryGroup I ℂ) :
    ((star U : unitaryGroup I ℂ) : Mat I) = (U : Mat I)ᴴ := Unitary.coe_star

private lemma conjU_star_conjU (U : unitaryGroup I ℂ) (X : Mat I) :
    conjU (star U) (conjU U X) = X := by
  rw [conjU_eq, conjU_eq, coe_star_unitary, Matrix.conjTranspose_conjTranspose]
  have h : (U : Mat I)ᴴ * (U : Mat I) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [← mul_assoc ((U : Mat I)ᴴ), ← mul_assoc ((U : Mat I)ᴴ), h, one_mul,
    mul_assoc X, h, mul_one]

private lemma conjU_smul (U : unitaryGroup I ℂ) (M : Mat I) (s : ℝ) :
    conjU U (s • M) = s • conjU U M :=
  (Unitary.conjStarAlgAut ℝ (Mat I) U).toAlgEquiv.toLinearEquiv.map_smul s M
omit [Fintype I] in
private lemma diag_smul (a : I → ℝ) (c : ℝ) : c • diag a = diag (fun i => c * a i) := by
  ext i j
  by_cases h : i = j <;> simp [diag, Matrix.diagonal, h, Complex.real_smul]

private def pinched [DecidableEq K] (g : I → K) (B : Mat I) : Mat I :=
  Matrix.of fun i j => if g i = g j then B i j else 0

private lemma block_diagonalization [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ) {B : Mat I}
    (hB : B.PosSemidef) : ∃ (U : unitaryGroup I ℂ) (b : I → ℝ), (∀ i, 0 ≤ b i) ∧
      pinched g B = conjU U (diag b) ∧ diag (a ∘ g) = conjU U (diag (a ∘ g)) ∧
      ∀ i j, g i ≠ g j → (U : Mat I) i j = 0 := by
  classical
  let F (k : K) := {i : I // g i = k}
  let e : (Σ k, F k) ≃ I := Equiv.sigmaFiberEquiv g
  let Bk (k : K) : Mat (F k) := B.submatrix Subtype.val Subtype.val
  have hBk (k : K) : (Bk k).PosSemidef := hB.submatrix _
  let V (k : K) := (hBk k).1.eigenvectorUnitary
  let b₀ (x : Σ k, F k) := (hBk x.1).1.eigenvalues x.2
  let R := reindexAlgEquiv ℂ ℂ e
  have hR (X : Mat (Σ k, F k)) (i j : I) : R X i j = X (e.symm i) (e.symm j) := rfl
  have hRstar (X : Mat (Σ k, F k)) : R Xᴴ = (R X)ᴴ := by
    ext i j
    simp only [hR, Matrix.conjTranspose_apply]
  have hRdiag (t : (Σ k, F k) → ℝ) : R (diag t) = diag (t ∘ e.symm) := by
    ext i j
    simp only [hR, diag, Matrix.diagonal, Function.comp_apply, Matrix.of_apply,
      Equiv.apply_eq_iff_eq]
  have hV : (blockDiagonal' (fun k => (V k : Mat (F k)))) *
      (blockDiagonal' (fun k => (V k : Mat (F k))))ᴴ = 1 := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have h : (fun k => (V k : Mat (F k)) * (V k : Mat (F k))ᴴ) = 1 := by
      funext k
      exact Matrix.mem_unitaryGroup_iff.mp (V k).2
    rw [h, Matrix.blockDiagonal'_one]
  let U : unitaryGroup I ℂ := ⟨R (blockDiagonal' fun k => (V k : Mat (F k))),
    Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, ← hRstar, ← map_mul, hV, map_one])⟩
  have hcast (k l : K) (h : k = l) (x : F k) :
      ((cast (congrArg F h) x : F l) : I) = (x : I) := by
    subst l
    rfl
  have hpinch : R (blockDiagonal' Bk) = pinched g B := by
    ext i j
    rw [hR, Matrix.blockDiagonal'_apply]
    change (if h : g i = g j then B i (((cast (congrArg F h.symm) (⟨j, rfl⟩ : F (g j))) : F (g i)) : I)
      else 0) = (if g i = g j then B i j else 0)
    split
    · rename_i h
      rw [hcast _ _ h.symm]
    · rfl
  have hconj (d : (k : K) → F k → ℝ) :
      R (blockDiagonal' fun k => conjU (V k) (diag (d k))) =
      conjU U (diag (fun i => d (e.symm i).1 (e.symm i).2)) := by
    have hdiag : blockDiagonal' (fun k => diag (d k)) =
        diag (fun x : Σ k, F k => d x.1 x.2) := Matrix.blockDiagonal'_diagonal _
    simp only [conjU_eq, Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_conjTranspose,
      map_mul, hRstar, hdiag, hRdiag, Function.comp_def, U]
  refine ⟨U, b₀ ∘ e.symm, fun i => (hBk (e.symm i).1).eigenvalues_nonneg _, ?_, ?_, ?_⟩
  · rw [← hpinch]
    change R (blockDiagonal' Bk) = conjU U (diag (fun i => (hBk (e.symm i).1).1.eigenvalues (e.symm i).2))
    rw [← hconj (fun k => (hBk k).1.eigenvalues)]
    have h : Bk = fun k => conjU (V k) (diag fun j => (hBk k).1.eigenvalues j) := by
      funext k
      exact spectral (hBk k)
    exact congrArg (fun M => R (blockDiagonal' M)) h
  · have hconst (k : K) : diag (fun _ : F k => a k) = (a k) • (1 : Mat (F k)) := by
      simpa [diag, ← Matrix.diagonal_one] using (diag_smul (fun _ : F k => 1) (a k)).symm
    have heq (k : K) : conjU (V k) (diag fun _ : F k => a k) = diag fun _ => a k := by
      rw [hconst, conjU_smul]
      simp [conjU]
    have h := hconj (fun k _ => a k)
    simp only [heq] at h
    have hdiag : blockDiagonal' (fun k => diag (fun _ : F k => a k)) =
        diag (fun x : Σ k, F k => a x.1) := Matrix.blockDiagonal'_diagonal _
    rw [hdiag] at h
    rw [hRdiag] at h
    exact h
  · intro i j hij
    change R (blockDiagonal' fun k => (V k : Mat (F k))) i j = 0
    rw [hR, Matrix.blockDiagonal'_apply]
    exact dif_neg hij

private lemma diag_conj_pinched [Fintype K] [DecidableEq K] (g : I → K) (B : Mat I) (U : unitaryGroup I ℂ)
    (hU : ∀ i j, g i ≠ g j → (U : Mat I) i j = 0) (i : I) :
    conjU (star U) B i i = conjU (star U) (pinched g B) i i := by
  simp only [conjU_eq, coe_star_unitary, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hij : g j = g i
  · by_cases hik : g k = g i
    · simp [pinched, hij, hik]
    · simp [hU k i hik]
  · simp [hU j i hij]

private lemma tr_diag_sandwich (a : I → ℝ) (B : Mat I) :
    tr (diag a * B * diag a) = ∑ i, (a i * a i) * (B i i).re := by
  rw [tr_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.mul_re]
  ring

private lemma pinched_trace_bound [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    {B : Mat I} (hB : B.PosSemidef) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    tr (mpow (diag (a ∘ g)) r * mpow B r * mpow (diag (a ∘ g)) r) ≤
      tr (mpow (diag (a ∘ g) * pinched g B * diag (a ∘ g)) r) := by
  obtain ⟨U, b, hb, hP, hA, hU⟩ := block_diagonalization g a hB
  let d := a ∘ g
  have hp (i : I) : (conjU (star U) B i i).re = b i := by
    rw [diag_conj_pinched g B U hU i, hP, conjU_star_conjU]
    simp [diag]
  have hleft : diag d * pinched g B * diag d =
      conjU U (diag fun i => d i * b i * d i) := by
    change diag d = conjU U (diag d) at hA
    calc
      _ = conjU U (diag d) * conjU U (diag b) * conjU U (diag d) := by
        rw [← hA, ← hP]
      _ = _ := by simp only [← conjU_mul, diag_mul_diag]
  have hright : tr (mpow (diag d) r * mpow B r * mpow (diag d) r) =
      tr (mpow (diag d) r * mpow (conjU (star U) B) r * mpow (diag d) r) := by
    change diag d = conjU U (diag d) at hA
    have hA' : conjU (star U) (diag d) = diag d := by
      conv_lhs => rw [hA, conjU_star_conjU]
    have hd : (diag d).PosSemidef := psd_diag _ fun i => ha (g i)
    conv_lhs => rw [← tr_conjU (star U) _, conjU_mul, conjU_mul,
      ← mpow_conjU _ hd, ← mpow_conjU _ hB, hA']
  have hnn : ∀ i, 0 ≤ d i := fun i => ha (g i)
  change tr (mpow (diag d) r * mpow B r * mpow (diag d) r) ≤
    tr (mpow (diag d * pinched g B * diag d) r)
  rw [hright, hleft, mpow_conjU _ (psd_diag _ fun i => mul_nonneg
    (mul_nonneg (hnn i) (hb i)) (hnn i)), tr_conjU]
  simp only [mpow_diag, tr_diag, tr_diag_sandwich]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.mul_rpow (mul_nonneg (hnn i) (hb i)) (hnn i),
    Real.mul_rpow (hnn i) (hb i), mul_right_comm, ← hp i]
  have hdp : 0 ≤ d i ^ r := Real.rpow_nonneg (hnn i) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (diag_le_rpow (conjU_psd (star U) hB) hr i) hdp) hdp

private lemma trace_mpow_mono {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hle : A ≤ B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : tr (mpow A r) ≤ tr (mpow B r) := by
  have hc : mpow A r ≤ mpow B r := by
    unfold mpow
    rw [← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real hB.nonneg]
    exact CFC.rpow_le_rpow hr hle
  have hh := (Complex.nonneg_iff.mp (Matrix.le_iff.mp hc).trace_nonneg).1
  simpa only [tr, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hh

private lemma pinched_trace_le_card [Fintype K] [DecidableEq K] (g : I → K)
    {X : Mat I} (hX : X.PosSemidef) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr0 : 0 < r) :
    tr (mpow (pinched g X) r) ≤ (Fintype.card K : ℝ) * tr (mpow X r) := by
  classical
  obtain ⟨U, b, hb, hP, _, hU⟩ := block_diagonalization g (fun _ => 0) hX
  let E (k : K) : Mat I := diag fun i => if g i = k then 1 else 0
  have hE (k : K) : (E k).PosSemidef := psd_diag _ fun i => by split <;> norm_num
  have hEsq (k : K) : E k * E k = E k := by
    change diag _ * diag _ = _
    rw [diag_mul_diag]
    congr 1
    funext i; split <;> norm_num
  have hEone (k : K) : E k ≤ 1 := by
    apply Matrix.le_iff.mpr
    have he : (1 : Mat I) - E k = diag (fun i => 1 - (if g i = k then 1 else 0)) := by
      ext i j
      by_cases hij : i = j <;> simp [E, diag, hij]
    rw [he]
    exact psd_diag _ fun i => by split <;> norm_num
  have hc (k : K) : tr (mpow (E k * X * E k) r) ≤ tr (mpow X r) := by
    let R := matrixRoot X
    have hR : Rᴴ = R := (root_psd hX).isHermitian.eq
    have hY : (R * E k * R).PosSemidef := by
      simpa only [hR] using (hE k).conjTranspose_mul_mul_same R
    have hy : R * E k * R ≤ X := by
      have h := sandwich_mono R (hEone k)
      rwa [hR, mul_one, root_sq hX] at h
    have he := sand_trace_eq hX (hE k).isHermitian r
    rw [hEsq, supportPower_eq _ hr0, supportPower_eq _ hr0] at he
    exact he.le.trans (trace_mpow_mono hY hX hy hr)
  have hblock (k : K) : E k * X * E k = conjU U (diag (fun i => if g i = k then b i else 0)) := by
    have hEq : E k * X * E k = E k * pinched g X * E k := by
      ext i j
      simp only [E, diag, Matrix.mul_diagonal, Matrix.diagonal_mul, pinched, Matrix.of_apply]
      split_ifs <;> simp_all
    have hcomm : Commute (E k) (U : Mat I) := by
      show E k * ↑U = ↑U * E k
      ext i j
      simp only [E, diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : g i = g j
      · rw [hij, mul_comm]
      · simp [hU _ _ hij]
    have hconj : conjU U (E k) = E k := by
      rw [conjU_eq, ← hcomm.eq, mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2, mul_one]
    rw [hEq, hP, ← hconj, ← conjU_mul, ← conjU_mul]
    congr 1
    change (diag _ * diag _) * diag _ = _
    rw [diag_mul_diag, diag_mul_diag]
    congr 1
    funext i; split <;> simp
  calc
    _ = ∑ i, b i ^ r := by
      rw [hP, mpow_conjU _ (psd_diag _ hb), mpow_diag, tr_conjU, tr_diag]
    _ = ∑ k : K, tr (mpow (E k * X * E k) r) := by
      simp only [hblock, fun k => mpow_conjU U (psd_diag (fun i => if g i = k then b i else 0)
        (fun i => by split; exact hb i; exact le_rfl)), mpow_diag, tr_conjU, tr_diag]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp [Real.zero_rpow hr0.ne']
    _ ≤ _ := (Finset.sum_le_sum fun k _ => hc k).trans_eq (by simp [nsmul_eq_mul])

private lemma pinching_estimate_reverse [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ)
    (ha : ∀ k, 0 ≤ a k) {B : Mat I} (hB : B.PosSemidef) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hr0 : 0 < r) :
    tr (mpow (diag (a ∘ g)) r * mpow B r * mpow (diag (a ∘ g)) r) ≤
      (Fintype.card K : ℝ) * tr (mpow (diag (a ∘ g) * B * diag (a ∘ g)) r) := by
  let A := diag (a ∘ g)
  have hA := psd_diag (a ∘ g) fun i => ha (g i)
  have hEq : A * pinched g B * A = pinched g (A * B * A) := by
    ext i j
    simp only [A, diag, Matrix.mul_diagonal, Matrix.diagonal_mul, pinched, Matrix.of_apply]
    split <;> simp
  exact (pinched_trace_bound g a ha hB hr).trans (hEq ▸ pinched_trace_le_card g (psd_sandwich hA hB) hr hr0)

omit [DecidableEq I] in
private lemma copies_mul (n : ℕ) (A B : Mat I) : copies n (A * B) = copies n A * copies n B := by
  ext x y
  simp only [copies, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k j => A (x k) j * B j (y k))

omit [Fintype I] in
private lemma copies_diag (n : ℕ) (a : I → ℝ) :
    copies n (diag a) = diag (fun x => ∏ k, a (x k)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [copies, diag, Complex.ofReal_prod]
  · have hxy : ∃ k, x k ≠ y k := by
      by_contra! hnone
      exact h (funext hnone)
    obtain ⟨k, hk⟩ := hxy
    simp only [diag, Matrix.diagonal_apply_ne _ h, copies, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)

omit [Fintype I] [DecidableEq I] in
private lemma copies_conjTranspose (n : ℕ) (A : Mat I) :
    copies n Aᴴ = (copies n A)ᴴ := by
  ext i j
  simp only [copies, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

omit [Fintype I] in
private lemma copies_one (n : ℕ) : copies n (1 : Mat I) = 1 := by
  have h (I : Type) [DecidableEq I] : diag (fun _ : I => 1) = (1 : Mat I) := by
    simp [diag, ← Matrix.diagonal_one]
  rw [← h I, copies_diag]
  simpa using h (Fin n → I)

private def copiesU (n : ℕ) (U : unitaryGroup I ℂ) : unitaryGroup (Fin n → I) ℂ :=
  ⟨copies n (U : Mat I), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, ← copies_conjTranspose, ← copies_mul,
      show (U : Mat I) * (U : Mat I)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, copies_one])⟩

private lemma copies_conjU (n : ℕ) (U : unitaryGroup I ℂ) (A : Mat I) :
    copies n (conjU U A) = conjU (copiesU n U) (copies n A) := by
  simp only [conjU_eq, copies_mul, copies_conjTranspose, copiesU]

private lemma copies_psd (n : ℕ) {A : Mat I} (hA : A.PosSemidef) :
    (copies n A).PosSemidef := by
  rw [spectral hA, copies_conjU, copies_diag]
  exact conjU_psd _ (psd_diag _ fun i => Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k))

private lemma copies_mpow (n : ℕ) {A : Mat I} (hA : A.PosSemidef) (r : ℝ) :
    copies n (mpow A r) = mpow (copies n A) r := by
  rw [spectral hA, mpow_conjU _ (psd_diag _ hA.eigenvalues_nonneg), mpow_diag, copies_conjU,
    copies_conjU, copies_diag, copies_diag, mpow_conjU _ (psd_diag _ fun i =>
      Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k)), mpow_diag]
  congr 2
  funext i
  exact Real.finsetProd_rpow _ _ (fun k _ => hA.eigenvalues_nonneg (i k)) r

private lemma tr_copies (n : ℕ) {A : Mat I} (hA : A.PosSemidef) : tr (copies n A) = tr A ^ n := by
  rw [spectral hA, copies_conjU, copies_diag, tr_conjU, tr_conjU, tr_diag, tr_diag]
  exact (Fintype.sum_pow _ n).symm

/-- Coordinates with the same multiplicities have the same tensor eigenvalue. -/
private def multiplicities (n : ℕ) (x : Fin n → I) : I → Fin (n + 1) :=
  fun i => ⟨(Finset.univ.filter fun k => x k = i).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => x k = i))⟩

private lemma tensor_diag_multiplicities (n : ℕ) (a : I → ℝ) :
    copies n (diag a) = diag ((fun c : I → Fin (n + 1) => ∏ i, a i ^ (c i).val) ∘ multiplicities n) := by
  rw [copies_diag]
  congr 1
  funext x
  simpa only [Function.comp_apply, multiplicities, Finset.prod_const] using
    (Finset.prod_fiberwise' Finset.univ x a).symm

private lemma tensor_pinching_limit {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (d : ℕ) (h : ∀ n : ℕ, x ^ n ≤ ((n : ℝ) + 1) ^ ((d : ℝ) * r) * y ^ n) : x ≤ y := by
  let c : ℝ := (d : ℝ) * r
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (n : ℝ)) * y)
      Filter.atTop (nhds y) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht' := (tendsto_rpow_div_mul_add c 1 (-1) (by norm_num)).comp ht
    have hrewrite : (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (1 * ((n : ℝ) + 1) + (-1)))) =
        (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (n : ℝ))) := by
      funext n
      simp
    change Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (c / (1 * ((n : ℝ) + 1) + (-1)))) _ _ at ht'
    rw [hrewrite] at ht'
    simpa only [one_mul] using ht'.mul_const y
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Filter.eventually_ne_atTop (0 : ℕ)] with n hn
  have he : (((n : ℝ) + 1) ^ (c / (n : ℝ)) * y) ^ n = ((n : ℝ) + 1) ^ c * y ^ n := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ c (by exact_mod_cast hn)]
  apply (pow_le_pow_iff_left₀ hx (by positivity) hn).mp
  rw [he]
  exact h n

private lemma diagonal_trace_inequality (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {B : Mat I} (hB : B.PosSemidef) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr0 : 0 < r) :
    tr (mpow (diag a) r * mpow B r * mpow (diag a) r) ≤ tr (mpow (diag a * B * diag a) r) := by
  let A := diag a
  have hA : A.PosSemidef := psd_diag a ha
  have hX := mpow_psd (psd_sandwich hA hB) r
  have hY := psd_sandwich (mpow_psd hA r) (mpow_psd hB r)
  apply tensor_pinching_limit (r := 1) (tr_nonneg hY) (tr_nonneg hX) (Fintype.card I)
  intro n
  rw [← tr_copies n hX, ← tr_copies n hY, copies_mpow n (psd_sandwich hA hB),
    copies_mul, copies_mul, copies_mul, copies_mul, copies_mpow n hA, copies_mpow n hB]
  change _ ≤ _ * tr (mpow (copies n (diag a) * copies n B * copies n (diag a)) r)
  rw [tensor_diag_multiplicities n a]
  have h := pinching_estimate_reverse (multiplicities n) (fun c : I → Fin (n + 1) => ∏ i, a i ^ (c i).val)
    (fun c => Finset.prod_nonneg fun i _ => pow_nonneg (ha i) _) (copies_psd n hB) hr hr0
  have hc : (Fintype.card (I → Fin (n + 1)) : ℝ) = ((n : ℝ) + 1) ^ ((Fintype.card I : ℝ) * 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      mul_one, Real.rpow_natCast]
  simpa only [hc] using h

private lemma reverse_trace_inequality {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr0 : 0 < r) : tr (mpow A r * mpow B r * mpow A r) ≤ tr (mpow (A * B * A) r) := by
  let U := hA.1.eigenvectorUnitary
  let D := diag hA.1.eigenvalues
  let C := conjU (star U) B
  have hD : D.PosSemidef := psd_diag _ hA.eigenvalues_nonneg
  have hC : C.PosSemidef := conjU_psd _ hB
  have hA' : A = conjU U D := spectral hA
  have hB' : conjU U C = B := by simpa only [star_star] using conjU_star_conjU (star U) B
  have h := diagonal_trace_inequality hA.1.eigenvalues hA.eigenvalues_nonneg hC hr hr0
  have hX : A * B * A = conjU U (D * C * D) := by rw [conjU_mul, conjU_mul, hB', ← hA']
  have hY : mpow A r * mpow B r * mpow A r = conjU U (mpow D r * mpow C r * mpow D r) := by
    simp only [conjU_mul, ← mpow_conjU _ hD, ← mpow_conjU _ hC, ← hA', hB']
  rw [hX, mpow_conjU _ (psd_sandwich hD hC), hY, tr_conjU, tr_conjU]
  exact h

end ReverseTraceComparison

section StateComparison
variable {I : Type} [Fintype I] [DecidableEq I]

private lemma power_order_product {B : Op I} (hB : B.PosSemidef) (u a : ℝ) :
    supportPower (supportPower B u) a = supportPower B (u*a) := by
  unfold supportPower
  rw [← cfc_comp' _ _ B _ (spectral_cfc_cont hB.isHermitian _) hB.isHermitian.isSelfAdjoint]
  · apply cfc_congr
    intro x hx
    have hx0 := spectrum_nonneg hB hx
    rcases (show 0 ≤ x from hx0).eq_or_lt with hx | hx
    · simp [← hx]
    · simp [hx.ne', (Real.rpow_pos_of_pos hx _).ne', Real.rpow_mul hx.le]
  · rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ((finite_range _).image _).continuousOn _

private lemma sand_le_petz_state {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : sandwichedD a A B ≤ petzD a A B := by
  unfold sandwichedD petzD
  split_ifs with hg
  · rfl
  change renyiLog a (sandTrace A B a) ≤ renyiLog a (petzTrace A B a)
  let t := (1-a)/(2*a)
  let S := supportPower B t
  have hS : S.PosSemidef := power_psd hB _
  have ht : t*a + t*a = 1-a := by
    dsimp [t]
    field_simp [ha.ne']
    ring
  have htrace : (supportPower S a * supportPower A a * supportPower S a).trace.re = petzTrace A B a := by
    rw [petzTrace, Matrix.trace_mul_comm (supportPower S a * supportPower A a), ← mul_assoc,
      Matrix.trace_mul_comm _ (supportPower A a), show supportPower S a = supportPower B (t*a) from
        power_order_product hB .., power_mul hB, ht]
  rcases lt_or_gt_of_ne ha1 with hlt | hgt
  · apply renyiLog_anti hlt
    rw [← htrace]
    have h := ReverseTraceComparison.reverse_trace_inequality hS hA ⟨ha.le,hlt.le⟩ ha
    change (supportPower S a * supportPower A a * supportPower S a).trace.re ≤
      (supportPower (S * A * S) a).trace.re
    simpa only [ReverseTraceComparison.supportPower_eq _ ha,
      QAlgorithms.Papers.Independent.Dependency50.P28.tr] using h
  · apply renyiLog_mono hgt
    rw [← htrace]
    exact QAlgorithms.Papers.Independent.Dependency50.P28.Lieb_Thirring S A hS hA a hgt

omit [DecidableEq I] in
private lemma traceRe_mono {A B : Op I} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have hh := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  simpa only [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hh

private lemma support_projector_le_one {A : Op I} (hA : A.PosSemidef) : supportPower A 0 ≤ 1 := by
  rw [power_zero hA]
  exact sub_le_self _ (kernel_proj_psd hA.isHermitian).nonneg

private lemma petzTrace_two_le {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hDom : A ≤ c • B) : petzTrace A B 2 ≤ c := by
  let S := supportPower B (-1/2)
  let R := matrixRoot A
  let T := S * R
  have hS : Sᴴ = S := (power_psd hB (-1/2)).isHermitian.eq
  have hR : Rᴴ = R := (root_psd hA.1).isHermitian.eq
  have hT : Tᴴ = R*S := by rw [show T = S*R from rfl, Matrix.conjTranspose_mul, hR, hS]
  have hTR : T*Tᴴ = S*A*S := by
    rw [hT, show T = S*R from rfl, ← root_sq hA.1]; noncomm_ring
  have hSB : S*B*S = supportPower B 0 := by
    rw [show S = supportPower B (-1/2) from rfl]
    conv_lhs => arg 1; arg 2; rw [← power_one hB]
    rw [power_mul hB, power_mul hB]
    norm_num
  have hTle : T*Tᴴ ≤ c • (1 : Op I) := by
    rw [hTR]
    have h := sandwich_mono S hDom
    rw [hS, Matrix.mul_smul, Matrix.smul_mul, hSB] at h
    exact h.trans (smul_le_smul_of_nonneg_left (support_projector_le_one hB) hc.le)
  have hnorm : ‖Tᴴ*T‖ ≤ c := by
    have h := (CStarAlgebra.norm_le_iff_le_algebraMap _ hc.le
      (Matrix.posSemidef_self_mul_conjTranspose T).nonneg).mpr
      (by rwa [Algebra.algebraMap_eq_smul_one])
    rwa [← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star,
      Matrix.star_eq_conjTranspose]
  have hle : Tᴴ*T ≤ c • (1 : Op I) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hc.le
      (Matrix.posSemidef_conjTranspose_mul_self T).nonneg).mp hnorm
  have hB' : S*S = supportPower B (-1) := by
    rw [show S = supportPower B (-1/2) from rfl, power_mul hB]; norm_num
  have hcon := sandwich_mono R hle
  rw [hR, Matrix.mul_smul, Matrix.smul_mul, mul_one, root_sq hA.1] at hcon
  have hmat : R * (Tᴴ * T) * R = A * supportPower B (-1) * A := by
    rw [hT, show T = S*R from rfl, ← hB', ← root_sq hA.1]; noncomm_ring
  rw [hmat] at hcon
  have ht := traceRe_mono hcon
  rw [Matrix.trace_smul, hA.2, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at ht
  rw [petzTrace, show (1 : ℝ) - 2 = -1 by norm_num, show (2 : ℝ) = 1+1 by norm_num,
    ← power_mul hA.1, power_one hA.1, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  exact ht

private lemma moment_neg_one_le {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    exponentialMoment (petzWeight hA.isHermitian hB.isHermitian) (logRatio hA.isHermitian hB.isHermitian) (-1) ≤ B.trace.re := by
  have htrace : exponentialMoment (petzWeight hA.isHermitian hB.isHermitian) (logRatio hA.isHermitian hB.isHermitian) (-1) =
      (supportPower A 0 * B).trace.re := by
    conv_rhs => arg 1; arg 1; arg 2; rw [← cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]
    simp only [supportPower, trace_cfc_product hA.isHermitian hB.isHermitian, exponentialMoment]
    apply Finset.sum_congr rfl
    intro p _
    let x := hA.isHermitian.eigenvalues p.2
    let y := hB.isHermitian.eigenvalues p.1
    let w := spectralOverlap hA.isHermitian hB.isHermitian p
    change (if y = 0 then 0 else w*x) * Real.exp (-1 * (Real.log x - Real.log y)) = w * scalarPower x 0 * y
    by_cases hx : x = 0
    · by_cases hy : y = 0 <;> simp [scalarPower, hx, hy]
    by_cases hy : y = 0
    · simp [hy]
    have hx' : 0 < x := lt_of_le_of_ne (hA.eigenvalues_nonneg p.2) (Ne.symm hx)
    have hy' : 0 < y := lt_of_le_of_ne (hB.eigenvalues_nonneg p.1) (Ne.symm hy)
    simp only [scalarPower, if_neg hx, if_neg hy, Real.rpow_zero, mul_one]
    rw [show -1 * (Real.log x - Real.log y) = Real.log y - Real.log x by ring,
      Real.exp_sub, Real.exp_log hx', Real.exp_log hy']
    field_simp
  rw [htrace, Matrix.trace_mul_comm]
  simpa only [mul_one] using traceProd_mono hB (support_projector_le_one hA)

private lemma petz_uniform_bound {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef)
    {c T a : ℝ} (hc : 0 < c) (hDom : A ≤ c • B) (hT : B.trace.re ≤ T)
    (ha1 : a ≠ 1) (hnear : |a-1| ≤ 1/2) :
    petzD a A B ≤ relativeD A B + (((8 * (c+T) / Real.log 2) * |a-1| : ℝ) : EReal) := by
  let w := petzWeight hA.1.isHermitian hB.isHermitian
  let x := logRatio hA.1.isHermitian hB.isHermitian
  let t := a-1
  have hs := support_of_le_smul hA.1 hDom
  have hsum : ∑ i, w i = 1 := petzWeight_sum hA hB hs
  have hpos : 0 < exponentialMoment w x t := moment_pos (petzWeight_nonneg hA.1 _) hsum _
  have hplus : exponentialMoment w x 1 ≤ c := by
    rw [← petzTrace_moment hA.1 hB, show (1 : ℝ) + 1 = 2 by norm_num]
    exact petzTrace_two_le hA hB hc hDom
  have hminus : exponentialMoment w x (-1) ≤ T := (moment_neg_one_le hA.1 hB).trans hT
  have h := moment_bound (x := x) (petzWeight_nonneg hA.1 _) hsum
    (add_le_add hplus hminus) (sub_ne_zero.mpr ha1) hnear
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htrace : petzTrace A B a = exponentialMoment w x t := by
    conv_lhs => rw [show a = 1+(a-1) by ring]
    exact petzTrace_moment hA.1 hB _
  have hrewrite : petzD a A B = renyiLog a (petzTrace A B a) := by
    change (if 1 < a ∧ ¬ SupportIncluded A B then ⊤ else renyiLog a (petzTrace A B a)) = _
    exact if_neg (fun h => h.2 hs)
  have hrel : relativeD A B = ((entropyNumerator A B / Real.log 2 : ℝ) : EReal) :=
    relativeD_supported hA.1 hB hs
  rw [hrewrite, hrel]
  rw [htrace, renyiLog, logExt_coe hpos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change Real.log (exponentialMoment w x t) / t ≤ (∑ i, w i * x i) + 8*(c+T)*|t| at h
  have hm : (∑ i, w i * x i) = entropyNumerator A B := petz_moment_mean hA.1 hB hs
  rw [hm] at h
  have he := div_le_div_of_nonneg_right h hlog.le
  calc
    _ = (Real.log (exponentialMoment w x t) / t) / Real.log 2 := by
      simp only [Real.logb, t, div_eq_mul_inv]
      ring
    _ ≤ _ := he
    _ = _ := by simp only [t, div_eq_mul_inv]; ring

end StateComparison

section ChannelConclusion
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

private lemma channel_limit {N M : Superop I J} (hN : IsChannel N) (hM : CP M)
    (D : ℝ → Divergence)
    (hstate : ∀ {K : Type} [Fintype K] [DecidableEq K] (A B : Op K),
      IsDensityMatrix A → B.PosSemidef → Tendsto (fun a => D a A B) orderOne (𝓝 (relativeD A B)))
    (hle : ∀ {K : Type} [Fintype K] [DecidableEq K] (A B : Op K), A.PosSemidef → B.PosSemidef →
      ∀ a : ℝ, 0 < a → a ≠ 1 → D a A B ≤ petzD a A B) :
    Tendsto (fun a => channelD (D a) N M) orderOne (𝓝 (channelD relativeD N M)) := by
  have hCPN : CP N := by
    obtain ⟨m,K,_,hK⟩ := hN
    exact ⟨m,K,hK⟩
  refine tendsto_order.mpr ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨r,hr⟩ := lt_iSup_iff.mp hv
    obtain ⟨X,hX⟩ := lt_iSup_iff.mp hr
    have hp := tensor_density hN X.2
    have hq := tensor_cp_pos hM X.2.1
    have ht := hstate (idTensorSuperop N X.1) (idTensorSuperop M X.1) hp hq
    filter_upwards [(tendsto_order.mp ht).1 v hX] with a ha
    exact ha.trans_le (state_le_channel (D a) N M X)
  · have hS : SupportIncluded (choi N) (choi M) := by
      by_contra hm
      obtain ⟨r,X,hX,hmX⟩ := choi_test_state hCPN hM hm
      have htop : relativeD (idTensorSuperop N X) (idTensorSuperop M X) = ⊤ := by simp [relativeD, hmX]
      have ht := state_le_channel relativeD N M ⟨X,hX⟩
      rw [htop] at ht
      exact (not_lt_of_ge (le_top.trans ht)) hv
    obtain ⟨c,hc,hDom⟩ := support_bound (choi_cp_psd hCPN) (choi_cp_psd hM) hS
    obtain ⟨T,hT,hTr⟩ := tensor_trace_bounded hM
    let k := 8 * (c+T) / Real.log 2
    obtain ⟨w,hw,hwv⟩ := exists_between hv
    let b := w.toReal
    have hb : (b : EReal) = w := EReal.coe_toReal (ne_top_of_lt hwv) (ne_bot_of_gt hw)
    have hcont : Continuous (fun a : ℝ => ((b + k * |a-1| : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have hlim : Tendsto (fun a : ℝ => ((b+k*|a-1| : ℝ) : EReal)) orderOne (𝓝 (b : EReal)) := by
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left (show orderOne ≤ 𝓝 1 from nhdsWithin_le_nhds)
    have hnear : ∀ᶠ a : ℝ in orderOne, |a-1| < 1/2 := by
      have h : Continuous (fun a : ℝ => |a-1|) := by fun_prop
      have ht := h.continuousAt (x := 1)
      apply mem_nhdsWithin_of_mem_nhds
      change (fun a : ℝ => |a-1|) ⁻¹' Iio (1/2 : ℝ) ∈ 𝓝 (1 : ℝ)
      exact ht.preimage_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [(tendsto_order.mp hlim).2 v (hb.symm ▸ hwv), hnear,
      self_mem_nhdsWithin (s := {a : ℝ | 0 < a ∧ a ≠ 1}) (a := 1)] with a ha hsmall hpunct
    apply lt_of_le_of_lt _ ha
    refine iSup_le fun r => iSup_le fun X => ?_
    let P := idTensorSuperop N X.1
    let Q := idTensorSuperop M X.1
    have hp : IsDensityMatrix P := tensor_density hN X.2
    have hq : Q.PosSemidef := tensor_cp_pos hM X.2.1
    have hDom' : P ≤ c • Q := lift_choi_le hCPN hM hDom X.2.1
    refine (hle P Q hp.1 hq a hpunct.1 hpunct.2).trans
      ((petz_uniform_bound hp hq hc hDom' (hTr X.1 X.2) hpunct.2 hsmall.le).trans ?_)
    rw [EReal.coe_add, hb]
    exact add_le_add_left ((state_le_channel relativeD N M X).trans hw.le) _

end ChannelConclusion

/-- Both Rényi channel divergences tend to the channel relative entropy at order one. -/
theorem solution {I : Type} [Fintype I] [Nonempty I]
    {J : Type} [Fintype J] [Nonempty J] (N M : Superop I J) (hN : IsChannel N) (hM : CP M) :
    Tendsto (fun a : ℝ => channelD (sandwichedD a) N M) orderOne (𝓝 (channelD relativeD N M)) ∧
    Tendsto (fun a : ℝ => channelD (petzD a) N M) orderOne (𝓝 (channelD relativeD N M)) := by
  constructor
  · exact channel_limit hN hM sandwichedD (fun _ _ hA hB => sand_state_limit hA hB)
      (fun _ _ hA hB _ ha ha1 => sand_le_petz_state hA hB ha ha1)
  · exact channel_limit hN hM petzD (fun _ _ hA hB => petz_state_limit hA hB)
      (fun _ _ _ _ _ _ _ => le_rfl)
