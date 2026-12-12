-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.channel_divergences_lowerSemicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:46:52.861034+00:00
-- url     : https://prove2.me/submissions/463a8e11-1b9e-4ae3-9d12-a630e9eddd84

import Definitions.hex_f9.hex_07.Def_QAlgorithms_Papers_Independent_Dependency50_P09

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
open Set Filter Matrix
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open Real
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P21 (Op)

section MatrixLemmas

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma geo_cfc_cont {A : Matrix I I ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (finite_range _).continuousOn _

private lemma geo_cfc_mul {A : Matrix I I ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (geo_cfc_cont hA _) (geo_cfc_cont hA _)).symm

private lemma geo_cfc_psd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hf i

private lemma geo_cfc_pd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply (Unitary.isUnit_coe (U := hA.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.zero_lt_real.mpr (hf i)

/-- Finite spectra allow one interpolating polynomial on both spectra. -/
private lemma geo_cfc_intertwine {A B L : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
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

private def geoRoot (A : Matrix I I ℂ) : Matrix I I ℂ := cfc Real.sqrt A
private def geoKerProj (A : Matrix I I ℂ) : Matrix I I ℂ := cfc (fun x : ℝ => if x = 0 then 1 else 0) A

private lemma geo_root_psd {A : Matrix I I ℂ} (hA : A.PosSemidef) : (geoRoot A).PosSemidef :=
  geo_cfc_psd A hA.isHermitian _ fun _ => Real.sqrt_nonneg _

private lemma geo_root_sq {A : Matrix I I ℂ} (hA : A.PosSemidef) : geoRoot A * geoRoot A = A := by
  unfold geoRoot
  rw [geo_cfc_mul hA.isHermitian]
  nth_rw 2 [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  apply cfc_congr
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

private lemma geo_ker_psd {A : Matrix I I ℂ} (hA : A.IsHermitian) : (geoKerProj A).PosSemidef :=
  geo_cfc_psd A hA _ fun _ => by split <;> norm_num

private lemma geo_ker_sq {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    geoKerProj A * geoKerProj A = geoKerProj A := by
  unfold geoKerProj
  rw [geo_cfc_mul hA]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> norm_num

private lemma geo_mul_ker {A : Matrix I I ℂ} (hA : A.IsHermitian) : A * geoKerProj A = 0 := by
  calc
    _ = cfc (fun x : ℝ => x * (if x = 0 then 1 else 0)) A := by
      rw [← geo_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    _ = 0 := by
      rw [← cfc_const_zero ℝ A]
      exact cfc_congr fun x _ => by split <;> simp_all

private lemma geo_root_mul_ker {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    geoRoot A * geoKerProj A = 0 := by
  rw [geoRoot, geoKerProj, geo_cfc_mul hA, ← cfc_const_zero ℝ A]
  exact cfc_congr fun x _ => by split <;> simp_all

private lemma geo_ker_mul_root {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    geoKerProj A * geoRoot A = 0 := by
  simpa [Matrix.conjTranspose_mul, (geo_root_psd hA).isHermitian.eq,
    (geo_ker_psd hA.isHermitian).isHermitian.eq] using
    congrArg Matrix.conjTranspose (geo_root_mul_ker hA.isHermitian)

private lemma geo_ker_fixed {A : Matrix I I ℂ} (hA : A.IsHermitian) {v : I → ℂ} (hv : A *ᵥ v = 0) :
    geoKerProj A *ᵥ v = v := by
  have hsplit : supportPower A (-1) * A + geoKerProj A = 1 := by
    have hmul : supportPower A (-1) * A = cfc (fun x : ℝ => (if x = 0 then 0 else x^(-1 : ℝ)) * x) A := by
      rw [← geo_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    rw [hmul, geoKerProj, ← cfc_add A _ _ (geo_cfc_cont hA _) (geo_cfc_cont hA _),
      ← cfc_const_one ℝ A]
    apply cfc_congr
    intro x _
    dsimp only
    split_ifs with hx
    · simp [hx]
    · rw [Real.rpow_neg_one, inv_mul_cancel₀ hx, add_zero]
  have hv' := congrArg (fun M : Matrix I I ℂ => M *ᵥ v) hsplit
  simpa [add_mulVec, ← mulVec_mulVec, hv] using hv'

private lemma geo_support_iff {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) :
    SupportIncluded ρ σ ↔ geoKerProj σ * geoRoot ρ = 0 := by
  have hr := (geo_root_psd hρ).isHermitian.eq
  have hk := (geo_ker_psd hσ).isHermitian.eq
  have hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker (geoRoot ρ).mulVecLin := by
    have hh := Matrix.ker_mulVecLin_conjTranspose_mul_self (geoRoot ρ)
    rwa [hr, geo_root_sq hρ] at hh
  have hflip : geoKerProj σ * geoRoot ρ = 0 ↔ geoRoot ρ * geoKerProj σ = 0 := by
    constructor <;> intro h <;> simpa [Matrix.conjTranspose_mul, hr, hk] using congrArg Matrix.conjTranspose h
  rw [hflip]
  unfold SupportIncluded
  rw [hker]
  change (∀ v : I → ℂ, v ∈ LinearMap.ker σ.mulVecLin →
    v ∈ LinearMap.ker (geoRoot ρ).mulVecLin) ↔ _
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h _ (by rw [Matrix.mulVec_mulVec, geo_mul_ker hσ, Matrix.zero_mulVec])
  · intro h v hv
    rw [← geo_ker_fixed hσ hv, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

private lemma geo_aug_pd {ρ C : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hC : C.PosDef) :
    (geoRoot ρ * C * geoRoot ρ + geoKerProj ρ).PosDef := by
  let R := geoRoot ρ
  let K := geoKerProj ρ
  have hR : R.IsHermitian := (geo_root_psd hρ).isHermitian
  have hK : K.PosSemidef := geo_ker_psd hρ.isHermitian
  have hX : (R * C * R).PosSemidef := by
    simpa only [hR.eq] using hC.posSemidef.conjTranspose_mul_mul_same R
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(hX.add hK).isHermitian, ?_⟩
  intro v hv
  rw [Matrix.add_mulVec, dotProduct_add]
  have hq : star v ⬝ᵥ (R * C * R) *ᵥ v = star (R *ᵥ v) ⬝ᵥ C *ᵥ (R *ᵥ v) := by
    simp only [← Matrix.mulVec_mulVec, Matrix.star_mulVec, dotProduct_mulVec, hR.eq]
  rw [hq]
  by_cases h : R *ᵥ v = 0
  · have hρv : ρ *ᵥ v = 0 := by
      rw [← geo_root_sq hρ, ← Matrix.mulVec_mulVec]
      simp [show geoRoot ρ *ᵥ v = 0 from h]
    rw [geo_ker_fixed hρ.isHermitian hρv, h]
    simpa using (dotProduct_star_self_pos_iff.mpr hv)
  · exact add_pos_of_pos_of_nonneg (hC.dotProduct_mulVec_pos h) (hK.dotProduct_mulVec_nonneg v)

private def geoWeight {B : Matrix I I ℂ} (hB : B.IsHermitian) (ρ : Matrix I I ℂ) (i : I) : ℝ :=
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  (Uᴴ * ρ * U) i i |>.re

private lemma geo_weight_nonneg {B ρ : Matrix I I ℂ} (hB : B.IsHermitian)
    (hρ : ρ.PosSemidef) (i : I) : 0 ≤ geoWeight hB ρ i :=
  (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same
    (hB.eigenvectorUnitary : Matrix I I ℂ)).diag_nonneg).1

private lemma geo_trace_cfc {B : Matrix I I ℂ} (hB : B.IsHermitian)
    (ρ : Matrix I I ℂ) (f : ℝ → ℝ) :
    (ρ * cfc f B).trace.re = ∑ i, geoWeight hB ρ i * f (hB.eigenvalues i) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ))
  change (ρ * (U * D * Uᴴ)).trace.re = _
  have heq : ρ * (U * D * Uᴴ) = (ρ * U * D) * Uᴴ := by simp only [mul_assoc]
  rw [heq, Matrix.trace_mul_comm (ρ * U * D) Uᴴ,
    show Uᴴ * (ρ * U * D) = (Uᴴ * ρ * U) * D by simp only [mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal, geoWeight, U]
  simp [Complex.mul_re]

private def geoInvShift (σ : Matrix I I ℂ) (e : ℝ) : Matrix I I ℂ :=
  cfc (fun x : ℝ => (x+e)⁻¹) σ

private def geoAug (ρ C : Matrix I I ℂ) : Matrix I I ℂ :=
  geoRoot ρ * C * geoRoot ρ + geoKerProj ρ

private lemma geo_invShift_pd {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 < e) :
    (geoInvShift σ e).PosDef :=
  geo_cfc_pd _ hσ.isHermitian _ fun i => inv_pos.mpr (add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he)

private lemma geo_shift_cfc {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) (e : ℝ) :
    cfc (fun x : ℝ => x+e) σ = σ + (e : ℂ) • 1 := by
  rw [cfc_add_const e (fun x : ℝ => x) σ, cfc_id' ℝ σ hσ.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The power in the regularized definition is computed on the fixed eigenbasis of σ. -/
private lemma geo_shift_power {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) (e t : ℝ) :
    supportPower (σ + (e : ℂ) • 1) t =
      cfc (fun x : ℝ => if x+e = 0 then 0 else (x+e)^t) σ := by
  rw [← geo_shift_cfc hσ.isHermitian e, supportPower]
  symm
  apply cfc_comp' (fun x : ℝ => if x = 0 then 0 else Real.rpow x t) (fun x : ℝ => x+e) σ
    _ (geo_cfc_cont hσ.isHermitian _) hσ.isHermitian.isSelfAdjoint
  rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact ((finite_range _).image _).continuousOn _

private lemma geo_shift_sq {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 < e) :
    let T := σ + (e : ℂ) • 1
    let S := supportPower T (-1/2)
    S.IsHermitian ∧ S*S = geoInvShift σ e ∧ S*T*S = 1 := by
  let T := σ + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  change S.IsHermitian ∧ S*S = geoInvShift σ e ∧ S*T*S = 1
  let f := fun x : ℝ => if x+e = 0 then 0 else (x+e)^(-1/2 : ℝ)
  have hS : S = cfc f σ := geo_shift_power hσ e (-1/2)
  have hT : T = cfc (fun x : ℝ => x+e) σ := (geo_shift_cfc hσ.isHermitian e).symm
  have hspec : ∀ x ∈ spectrum ℝ σ, 0 < x+e := by
    rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he
  have hsquare (x : ℝ) (hx : 0 < x+e) : f x * f x = (x+e)⁻¹ := by
    rw [show f x = (x+e)^(-1/2 : ℝ) by simp [f, hx.ne'], ← Real.rpow_add hx,
      show (-1/2 : ℝ) + (-1/2) = -1 by norm_num, Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    exact (geo_cfc_psd σ hσ.isHermitian f (fun i => by
      have hpos := add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he
      simpa only [f, if_neg hpos.ne'] using (Real.rpow_nonneg hpos.le (-1/2 : ℝ)))).isHermitian
  · rw [hS, geo_cfc_mul hσ.isHermitian, geoInvShift]
    exact cfc_congr fun x hx => hsquare x (hspec x hx)
  · rw [hS, hT, geo_cfc_mul hσ.isHermitian, geo_cfc_mul hσ.isHermitian,
      ← cfc_const_one ℝ σ]
    apply cfc_congr
    intro x hx
    change f x * (x+e) * f x = 1
    rw [mul_right_comm, hsquare x (hspec x hx), inv_mul_cancel₀ (hspec x hx).ne']

/-- The regularized trace is a spectral moment weighted by the state. -/
private lemma geo_trace_regular {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {e : ℝ} (he : 0 < e) (r : ℝ) :
    let T := σ + (e : ℂ) • 1
    let S := supportPower T (-1/2)
    (T * supportPower (S * ρ * S) (1+r)).trace.re =
      (ρ * cfc (fun x : ℝ => x^r) (geoAug ρ (geoInvShift σ e))).trace.re := by
  let T := σ + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  let R := geoRoot ρ
  let K := geoKerProj ρ
  let B := geoAug ρ (geoInvShift σ e)
  let A := S * R
  let Y := S * ρ * S
  change (T * supportPower Y (1+r)).trace.re = (ρ * cfc (fun x : ℝ => x^r) B).trace.re
  obtain ⟨hS, hSq, hSTS⟩ := geo_shift_sq hσ he
  change S.IsHermitian at hS
  change S*S = _ at hSq
  change S*T*S = 1 at hSTS
  have hR : Rᴴ = R := (geo_root_psd hρ).isHermitian.eq
  have hRR : R * R = ρ := geo_root_sq hρ
  have hA : Aᴴ = R * S := by simp [A, Matrix.conjTranspose_mul, hS.eq, hR]
  have hY : Y = A*Aᴴ := by rw [hA]; simp only [Y, A, ← hRR, mul_assoc]
  have hB : B = Aᴴ*A + K := by
    rw [hA]; dsimp [A, B, K, geoAug]; rw [← hSq]; simp only [R, mul_assoc]
  have hTY : Aᴴ*T*A = ρ := by
    rw [hA, ← hRR]; dsimp [A]
    calc
      R * S * T * (S * R) = R * (S * T * S) * R := by simp only [mul_assoc]
      _ = _ := by rw [hSTS, mul_one]
  have hAY : Aᴴ * Y = B * Aᴴ := by
    rw [hY, hB, add_mul, hA, ← mul_assoc K, geo_ker_mul_root hρ, zero_mul, add_zero]
    simp only [mul_assoc]
  have hY' : Y.IsHermitian := hY ▸ (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hB' : B.IsHermitian := (geo_aug_pd hρ (geo_invShift_pd hσ he)).isHermitian
  let g := fun x : ℝ => x^r
  have hpow : supportPower Y (1+r) = Y * cfc g Y := by
    unfold supportPower
    calc
      _ = cfc (fun x : ℝ => x * g x) Y := by
        apply cfc_congr
        rw [hY'.spectrum_real_eq_range_eigenvalues]
        have hYpsd : Y.PosSemidef := hY ▸ Matrix.posSemidef_self_mul_conjTranspose A
        rintro _ ⟨i, rfl⟩
        have hnon := hYpsd.eigenvalues_nonneg i
        rcases hnon.eq_or_lt with hzero | hpos
        · simp [← hzero]
        · simp only [if_neg hpos.ne', g]
          change (hY'.eigenvalues i) ^ (1+r : ℝ) = _
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ = _ := by rw [← geo_cfc_mul hY', cfc_id' ℝ Y hY'.isSelfAdjoint]
  have hinter := geo_cfc_intertwine hB' hY' hAY.symm g
  rw [hpow, show Y * cfc g Y = A * (Aᴴ * cfc g Y) by rw [hY, mul_assoc], ← hinter]
  congr 1
  calc
    _ = (T * A * cfc g B * Aᴴ).trace := by simp only [mul_assoc]
    _ = (Aᴴ * (T * A * cfc g B)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hTY]

omit [DecidableEq I] in
private lemma geo_trace_cont : Continuous (fun A : Matrix I I ℂ => A.trace.re) := by
  unfold Matrix.trace Matrix.diag
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_apply_apply i i)

private lemma geo_trace_prod_nonneg {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  calc
    0 ≤ ∑ i, geoWeight hB.isHermitian A i * hB.isHermitian.eigenvalues i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (geo_weight_nonneg hB.isHermitian hA i) (hB.eigenvalues_nonneg i)
    _ = (A * cfc (fun x : ℝ => x) B).trace.re := (geo_trace_cfc hB.isHermitian A (fun x : ℝ => x)).symm
    _ = _ := by rw [cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]

private lemma spectrum_nonneg {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    spectrum ℝ A ⊆ Ici 0 := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_nonneg i

private lemma power_pos_eq {A : Matrix I I ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    supportPower A p = A ^ p := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg]
  exact cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx, Real.zero_rpow hp.ne']

private lemma power_psd {A : Matrix I I ℂ} (hA : A.PosSemidef) (p : ℝ) :
    (supportPower A p).PosSemidef :=
  geo_cfc_psd _ hA.isHermitian _ fun i => by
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

private lemma continuous_power {X : Type*} [TopologicalSpace X] {A : X → Matrix I I ℂ}
    (hA : Continuous A) (hp : ∀ x, (A x).PosSemidef) {p : ℝ} (ht : 0 < p) :
    Continuous (fun x => supportPower (A x) p) := by
  have heq (x : X) : supportPower (A x) p = cfc (fun t : ℝ => t ^ p) (A x) :=
    cfc_congr fun t _ => by by_cases h : t = 0 <;> simp [h, Real.zero_rpow ht.ne']
  simp_rw [heq]
  exact cfc_cont_of_cont hA hp _ (Real.continuous_rpow_const ht.le).continuousOn

omit [DecidableEq I] in
private lemma traceRe_mono {A B : Matrix I I ℂ} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have hh := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  simpa only [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hh

private lemma traceProd_mono {W A B : Matrix I I ℂ} (hW : W.PosSemidef) (h : A ≤ B) :
    (W * A).trace.re ≤ (W * B).trace.re := by
  have hh := geo_trace_prod_nonneg hW (Matrix.le_iff.mp h)
  simpa only [mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hh

omit [DecidableEq I] in
private lemma sandwich_mono {A B : Matrix I I ℂ} (R : Matrix I I ℂ) (h : A ≤ B) :
    Rᴴ * A * R ≤ Rᴴ * B * R := by
  apply Matrix.le_iff.mpr
  simpa only [mul_sub, sub_mul] using (Matrix.le_iff.mp h).conjTranspose_mul_mul_same R

private lemma power_mul {A : Matrix I I ℂ} (hA : A.PosSemidef) (p q : ℝ) :
    supportPower A p * supportPower A q = supportPower A (p+q) := by
  unfold supportPower
  rw [geo_cfc_mul hA.isHermitian]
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

private lemma ker_power {A : Matrix I I ℂ} (hA : A.PosSemidef) (p : ℝ) :
    LinearMap.ker (supportPower A p).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor <;> intro hv
  · rw [← power_one hA, show (1 : ℝ) = (1-p)+p by ring, ← power_mul hA,
      ← mulVec_mulVec, hv, Matrix.mulVec_zero]
  · rw [show p = (p-1)+1 by ring, ← power_mul hA, power_one hA, ← mulVec_mulVec,
      hv, Matrix.mulVec_zero]

omit [DecidableEq I] in
private lemma traceRe_pos {A : Matrix I I ℂ} (hA : A.PosSemidef) (hn : A ≠ 0) :
    0 < A.trace.re :=
  (Complex.pos_iff.mp (lt_of_le_of_ne hA.trace_nonneg
    (Ne.symm (hA.trace_eq_zero_iff.not.mpr hn)))).1

private lemma ker_sandwich_zero_iff {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let R := geoRoot A
    R * geoKerProj B * R = 0 ↔ SupportIncluded A B := by
  dsimp only
  have hh : (geoKerProj B * geoRoot A)ᴴ * (geoKerProj B * geoRoot A) =
      geoRoot A * geoKerProj B * geoRoot A := by
    rw [conjTranspose_mul, (geo_root_psd hA).isHermitian.eq, (geo_ker_psd hB).isHermitian.eq]
    calc
      _ = geoRoot A * (geoKerProj B * geoKerProj B) * geoRoot A := by noncomm_ring
      _ = _ := by rw [geo_ker_sq hB]
  rw [← hh, Matrix.conjTranspose_mul_self_eq_zero, geo_support_iff hA hB]

end MatrixLemmas

private def renyiLog (a x : ℝ) : EReal := ((1 / (a - 1) : ℝ) : EReal) * logExt (x : EReal)

private lemma logExt_coe_pos {x : ℝ} (hx : 0 < x) :
    logExt (x : EReal) = (Real.logb 2 x : EReal) := by
  simp [logExt, not_le.mpr hx]

private lemma logExt_continuous : Continuous (fun x : ℝ => logExt (x : EReal)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < x
  · have h := continuous_coe_real_ereal.continuousAt.comp
      (Real.continuousAt_logb (b := 2) hx.ne')
    refine h.congr ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (logExt_coe_pos hy).symm
  · have hx' : x ≤ 0 := le_of_not_gt hx
    have heq : logExt (x : EReal) = ⊥ := by simp [logExt, hx']
    unfold ContinuousAt
    change Tendsto (fun y : ℝ => logExt (y : EReal)) (𝓝 x) (𝓝 (logExt (x : EReal)))
    rw [heq, EReal.tendsto_nhds_bot_iff_real]
    intro b
    have hsmall := (tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero (b := 2) (by norm_num))) (b-1)
    rw [eventually_nhdsWithin_iff] at hsmall
    obtain ⟨s, hs, hso, hs0⟩ := eventually_nhds_iff.mp hsmall
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hso.mem_nhds hs0)
    filter_upwards [gt_mem_nhds (hx'.trans_lt hδ)] with y hy
    by_cases hy0 : 0 < y
    · rw [logExt_coe_pos hy0, EReal.coe_lt_coe_iff]
      have hyb : y ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hy0] using hy
      exact lt_of_le_of_lt (hs y (hball hyb) hy0) (by linarith)
    · simp [logExt, le_of_not_gt hy0]

private lemma renyiLog_continuous (a : ℝ) : Continuous (renyiLog a) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact EReal.Tendsto.const_mul logExt_continuous.continuousAt
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

private lemma logExt_monotone_coe : Monotone (fun x : ℝ => logExt (x : EReal)) := by
  intro x y h
  change logExt (x : EReal) ≤ logExt (y : EReal)
  by_cases hx : 0 < x
  · rw [logExt_coe_pos hx, logExt_coe_pos (hx.trans_le h), EReal.coe_le_coe_iff]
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

private lemma renyiLog_atTop {a : ℝ} (ha : 1 < a) : Tendsto (renyiLog a) atTop (𝓝 ⊤) := by
  have ha' : 0 < (1 / (a - 1) : ℝ) := one_div_pos.mpr (sub_pos.mpr ha)
  refine (EReal.tendsto_coe_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).const_mul_atTop ha')).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [renyiLog, logExt_coe_pos hx, EReal.coe_mul]

private lemma liminf_eq_iSup_pos {f : ℝ → EReal} (hf : AntitoneOn f (Ioi 0)) :
    liminf f (𝓝[>] (0 : ℝ)) = ⨆ e : Ioi (0 : ℝ), f e := by
  rw [(nhdsGT_basis (0 : ℝ)).liminf_eq_iSup_iInf]
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    obtain ⟨e, he⟩ := exists_between hr
    exact (iInf₂_le e he).trans (le_iSup (fun e : Ioi (0 : ℝ) => f e) ⟨e, he.1⟩)
  · apply iSup_le
    intro e
    refine le_iSup₂_of_le (e : ℝ) e.2 (le_iInf₂ fun i hi => ?_)
    exact hf hi.1 e.2 hi.2.le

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

private abbrev StatePair (I : Type) [Fintype I] :=
  {p : Op I × Op I // p.1.PosSemidef ∧ p.2.PosSemidef}

private lemma continuous_coeff_tensor {R I J : Type} [Fintype I] (X : Op (R × I)) :
    Continuous (fun K : MapCoefficients I J => idTensorSuperop (coeffMap K) X) := by
  refine continuous_matrix fun p q => ?_
  simp only [idTensorSuperop, Matrix.of_apply, coeffMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private lemma pair_lsc {I J : Type} [Fintype I] [Fintype J] (D : Divergence)
    (hD : ∀ {K : Type} [Fintype K] [DecidableEq K], LowerSemicontinuous
      (fun p : StatePair K => D p.1.1 p.1.2)) :
    LowerSemicontinuous (pairD (I := I) (J := J) D) := by
  classical
  unfold pairD channelD
  apply lowerSemicontinuous_iSup
  intro r
  apply lowerSemicontinuous_iSup
  intro X
  have hcp (p : ChannelPair I J) : CP (coeffMap p.1.1) := by
    obtain ⟨m, K, _, hK⟩ := p.2.1
    exact ⟨m, K, hK⟩
  let f (p : ChannelPair I J) : StatePair (Fin r × J) :=
    ⟨(idTensorSuperop (coeffMap p.1.1) X.1, idTensorSuperop (coeffMap p.1.2) X.1),
      tensor_cp_pos (hcp p) X.2.1, tensor_cp_pos p.2.2 X.2.1⟩
  have hf : Continuous f :=
    ((continuous_coeff_tensor X.1 |>.comp (continuous_fst.comp continuous_subtype_val)).prodMk
     (continuous_coeff_tensor X.1 |>.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  exact hD.comp hf

end ChannelLift

section TracePower
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private lemma psd_conj {A R : Matrix I I ℂ} (hA : A.PosSemidef) (hR : R.IsHermitian) :
    (R * A * R).PosSemidef := by
  simpa only [hR.eq] using hA.conjTranspose_mul_mul_same R

private lemma unitary_diag_spectral {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup I ℂ) (f : ℝ → ℝ) (i : I) :
    let W : Matrix I I ℂ := (U : Matrix I I ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix I I ℂ)
    (((U : Matrix I I ℂ)ᴴ * cfc f A * (U : Matrix I I ℂ)) i i).re =
      ∑ j, Complex.normSq (W i j) * f (hA.eigenvalues j) := by
  let V : Matrix I I ℂ := hA.eigenvectorUnitary
  let W : Matrix I I ℂ := (U : Matrix I I ℂ)ᴴ * V
  let D := diagonal (fun j => (f (hA.eigenvalues j) : ℂ))
  change (((U : Matrix I I ℂ)ᴴ * cfc f A * (U : Matrix I I ℂ)) i i).re = _
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hs : (U : Matrix I I ℂ)ᴴ * (V * D * Vᴴ) * (U : Matrix I I ℂ) = W * D * Wᴴ := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  change (((U : Matrix I I ℂ)ᴴ * (V * D * Vᴴ) * (U : Matrix I I ℂ)) i i).re = _
  rw [hs, Matrix.mul_apply]
  simp only [Complex.re_sum, Matrix.mul_diagonal, D, conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma conj_diag_trace {A : Matrix I I ℂ} (U : Matrix.unitaryGroup I ℂ) :
    (∑ i, (((U : Matrix I I ℂ)ᴴ * A * (U : Matrix I I ℂ)) i i).re) = A.trace.re := by
  rw [← Complex.re_sum]
  change (((U : Matrix I I ℂ)ᴴ * A * (U : Matrix I I ℂ)).trace).re = _
  rw [Matrix.trace_mul_cycle]
  have h := Unitary.coe_mul_star_self U
  change (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 at h
  rw [h, one_mul]

/-- Positive powers preserve trace order. Above order one, apply scalar Jensen in an
eigenbasis of the smaller matrix. -/
private lemma power_trace_mono {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) {p : ℝ} (hp : 0 < p) :
    (supportPower A p).trace.re ≤ (supportPower B p).trace.re := by
  by_cases h : p ≤ 1
  · rw [power_pos_eq hA hp, power_pos_eq hB hp]
    exact traceRe_mono (CFC.rpow_le_rpow ⟨hp.le, h⟩ hAB)
  let U := hA.isHermitian.eigenvectorUnitary
  let V := hB.isHermitian.eigenvectorUnitary
  let W : Matrix I I ℂ := (U : Matrix I I ℂ)ᴴ * (V : Matrix I I ℂ)
  have hW : W * Wᴴ = 1 := by
    have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := Unitary.coe_star_mul_self U
    have hV : (V : Matrix I I ℂ) * (V : Matrix I I ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
    dsimp only [W]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
      ← mul_assoc (V : Matrix I I ℂ), hV, one_mul, hU]
  have hw (i : I) : ∑ j, Complex.normSq (W i j) = 1 := by
    have hh := congrArg (fun M : Matrix I I ℂ => (M i i).re) hW
    simpa [Matrix.mul_apply, Complex.mul_conj] using hh
  let f : ℝ → ℝ := fun x => x ^ p
  have hAc : supportPower A p = cfc f A := by
    rw [power_pos_eq hA hp, CFC.rpow_eq_cfc_real hA.nonneg]
  have hBc : supportPower B p = cfc f B := by
    rw [power_pos_eq hB hp, CFC.rpow_eq_cfc_real hB.nonneg]
  have hAdiag (g : ℝ → ℝ) :
      (U : Matrix I I ℂ)ᴴ * cfc g A * (U : Matrix I I ℂ) =
        diagonal (fun j => (g (hA.isHermitian.eigenvalues j) : ℂ)) := by
    have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := Unitary.coe_star_mul_self U
    rw [hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    change (U : Matrix I I ℂ)ᴴ * ((U : Matrix I I ℂ) * _ * (U : Matrix I I ℂ)ᴴ) * _ = _
    let D := diagonal (fun j => (g (hA.isHermitian.eigenvalues j) : ℂ))
    change (U : Matrix I I ℂ)ᴴ * ((U : Matrix I I ℂ) * D * (U : Matrix I I ℂ)ᴴ) * (U : Matrix I I ℂ) = D
    calc
      _ = ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) * D *
          ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) := by noncomm_ring
      _ = D := by rw [hU, one_mul, mul_one]
  rw [hAc, hBc, ← conj_diag_trace U (A := cfc f A), ← conj_diag_trace U (A := cfc f B), hAdiag f]
  apply Finset.sum_le_sum
  intro i _
  rw [diagonal_apply_eq, Complex.ofReal_re, unitary_diag_spectral hB.isHermitian U f i]
  have hd0 : 0 ≤ ((U : Matrix I I ℂ)ᴴ * B * (U : Matrix I I ℂ) -
      (U : Matrix I I ℂ)ᴴ * A * (U : Matrix I I ℂ)) i i :=
    (Matrix.le_iff.mp (sandwich_mono (U : Matrix I I ℂ) hAB)).diag_nonneg
  have hd := (Complex.nonneg_iff.mp hd0).1
  rw [Matrix.sub_apply, Complex.sub_re, sub_nonneg] at hd
  conv at hd => lhs; rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, hAdiag (fun x => x)]
  simp only [diagonal_apply_eq, Complex.ofReal_re] at hd
  rw [← cfc_id' ℝ B hB.isHermitian.isSelfAdjoint, unitary_diag_spectral hB.isHermitian U (fun x => x) i] at hd
  refine (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp.le (hA.eigenvalues_nonneg i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (hB.eigenvalues_nonneg j)) hd).trans ?_
  simpa only [smul_eq_mul, id_eq, f] using
    (convexOn_rpow (le_of_not_ge h)).map_sum_le
      (t := Finset.univ) (p := hB.isHermitian.eigenvalues)
      (fun j _ => Complex.normSq_nonneg (W i j)) (hw i) (fun j _ => hB.eigenvalues_nonneg j)

private lemma power_scale {A : Matrix I I ℂ} (hA : A.PosSemidef) {s p : ℝ} (hs : 0 ≤ s)
    (hp : 0 < p) : supportPower (s • A) p = s ^ p • supportPower A p := by
  rw [power_pos_eq (hA.smul hs) hp, power_pos_eq hA hp,
    CFC.rpow_eq_cfc_real (hA.smul hs).nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
    ← cfc_comp_const_mul s (fun t : ℝ => t ^ p) A (Real.continuous_rpow_const hp.le).continuousOn
      hA.isHermitian.isSelfAdjoint,
    ← cfc_const_mul _ _ A (geo_cfc_cont hA.isHermitian _)]
  exact cfc_congr fun x hx => Real.mul_rpow hs (spectrum_nonneg hA hx)

private lemma power_ne_zero {A : Matrix I I ℂ} (hA : A.PosSemidef) (hn : A ≠ 0) (p : ℝ) :
    supportPower A p ≠ 0 := by
  intro h
  apply hn
  rw [← power_one hA, show (1 : ℝ) = p + (1-p) by ring, ← power_mul hA, h, zero_mul]

private lemma trace_power_flip (X : Matrix I I ℂ) (p : ℝ) :
    (supportPower (X * Xᴴ) p).trace.re = (supportPower (Xᴴ * X) p).trace.re := by
  have hfactor {A : Matrix I I ℂ} (hA : A.PosSemidef) :
      supportPower A p = A * supportPower A (p-1) := by
    conv_rhs => arg 1; rw [← power_one hA]
    rw [power_mul hA, show (1 : ℝ) + (p-1) = p by ring]
  have hL := Matrix.posSemidef_self_mul_conjTranspose X
  have hR := Matrix.posSemidef_conjTranspose_mul_self X
  have hinter : supportPower (Xᴴ * X) (p-1) * Xᴴ = Xᴴ * supportPower (X * Xᴴ) (p-1) :=
    geo_cfc_intertwine hR.isHermitian hL.isHermitian (mul_assoc _ _ _) _
  rw [hfactor hL, hfactor hR, mul_assoc X, ← hinter, ← mul_assoc X,
    Matrix.trace_mul_cycle, mul_assoc]

private lemma sand_trace_eq {ρ S : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hS : S.IsHermitian) (p : ℝ) :
    (supportPower (S * ρ * S) p).trace.re =
      (supportPower (geoRoot ρ * (S * S) * geoRoot ρ) p).trace.re := by
  let R := geoRoot ρ
  let X := S * R
  have hX : Xᴴ = R * S := by
    simp [X, R, Matrix.conjTranspose_mul, (geo_root_psd hρ).isHermitian.eq, hS.eq]
  have h₁ : X * Xᴴ = S * ρ * S := by
    rw [hX, ← geo_root_sq hρ]
    dsimp only [X, R]
    noncomm_ring
  have h₂ : Xᴴ * X = R * (S * S) * R := by
    rw [hX]
    dsimp only [X]
    noncomm_ring
  rw [← h₁, trace_power_flip, h₂]

end TracePower

section Shift
variable {I : Type} [Fintype I] [DecidableEq I]

private def shift (B : Op I) (e : ℝ) : Op I := B + (e : ℂ) • 1

private def shiftedPower (B : Op I) (e t : ℝ) : Op I := cfc (fun x : ℝ => (x+e)^t) B

omit [Fintype I] in
private lemma shift_psd {B : Op I} (hB : B.PosSemidef) {e : ℝ} (he : 0 ≤ e) :
    (shift B e).PosSemidef := by
  have hh : (((e : ℂ) • (1 : Op I))).PosSemidef := by
    have hh (y : ℝ) : y • (1 : Op I) = (y : ℂ) • (1 : Op I) := by ext i j; rfl
    rw [← hh]
    exact (Matrix.PosSemidef.one (n := I) (R := ℂ)).smul he
  exact hB.add hh

private lemma shiftedPower_eq {B : Op I} (hB : B.PosSemidef) {e : ℝ} (he : 0 < e) (t : ℝ) :
    supportPower (shift B e) t = shiftedPower B e t := by
  rw [shift, geo_shift_power hB]
  apply cfc_congr
  intro x hx
  exact if_neg (add_pos_of_nonneg_of_pos (spectrum_nonneg hB hx) he).ne'

private lemma shiftedPower_psd {B : Op I} (hB : B.PosSemidef) {e : ℝ} (he : 0 < e) (t : ℝ) :
    (shiftedPower B e t).PosSemidef := by
  rw [← shiftedPower_eq hB he]
  exact power_psd (shift_psd hB he.le) t

private lemma continuous_shiftedPower {X : Type*} [TopologicalSpace X] {B : X → Op I}
    (hB : Continuous B) (hpsd : ∀ x, (B x).PosSemidef) {e : ℝ} (he : 0 < e) (t : ℝ) :
    Continuous (fun x => shiftedPower (B x) e t) := by
  refine cfc_cont_of_cont hB hpsd _ ?_
  intro x hx
  have hx' : (x+e) ≠ 0 := (add_pos_of_nonneg_of_pos hx he).ne'
  have hc : ContinuousAt (fun y : ℝ => y+e) x := by fun_prop
  have ht : ContinuousAt (fun z : ℝ => z^t) ((fun y : ℝ => y+e) x) :=
    Real.continuousAt_rpow_const _ t (Or.inl hx')
  exact (ht.comp (f := fun y : ℝ => y+e) (x := x) hc).continuousWithinAt

private lemma shiftedPower_mono {B : Op I} (hB : B.PosSemidef) {e f t : ℝ}
    (he : 0 < e) (hef : e ≤ f) (ht : 0 ≤ t) : shiftedPower B e t ≤ shiftedPower B f t := by
  refine (cfc_le_iff _ _ B (geo_cfc_cont hB.isHermitian _) (geo_cfc_cont hB.isHermitian _)
    hB.isHermitian.isSelfAdjoint).mpr fun x hx => ?_
  exact Real.rpow_le_rpow (add_nonneg (spectrum_nonneg hB hx) he.le) (add_le_add_right hef x) ht

private lemma shiftedPower_anti {B : Op I} (hB : B.PosSemidef) {e f t : ℝ}
    (he : 0 < e) (hef : e ≤ f) (ht : t ≤ 0) : shiftedPower B f t ≤ shiftedPower B e t := by
  refine (cfc_le_iff _ _ B (geo_cfc_cont hB.isHermitian _) (geo_cfc_cont hB.isHermitian _)
    hB.isHermitian.isSelfAdjoint).mpr fun x hx => ?_
  exact Real.rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos (spectrum_nonneg hB hx) he)
    (add_le_add_right hef x) ht

private def truncatedPower (B : Op I) (e t : ℝ) : Op I :=
  cfc (fun x : ℝ => if x = 0 then 0 else (x+e)^t) B

private lemma continuousAt_truncatedPower {B : Op I} (hB : B.IsHermitian) (t : ℝ) :
    ContinuousAt (fun e => truncatedPower B e t) 0 := by
  simp only [truncatedPower, hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
  apply Continuous.continuousAt (continuous_id.matrix_diagonal) |>.comp
  apply continuousAt_pi.mpr
  intro i
  change ContinuousAt (fun e : ℝ => ((if hB.eigenvalues i = 0 then 0 else
    (hB.eigenvalues i+e)^t : ℝ) : ℂ)) 0
  by_cases hi : hB.eigenvalues i = 0
  · simp [hi, continuousAt_const]
  · simp only [hi, if_false]
    apply Complex.continuous_ofReal.continuousAt.comp
    exact (Real.continuousAt_rpow_const (hB.eigenvalues i + 0) t
      (Or.inl (by simpa using hi))).comp (continuousAt_const.add continuousAt_id)

private lemma shiftedPower_decomp {B : Op I} (hB : B.IsHermitian) (e t : ℝ) :
    shiftedPower B e t = truncatedPower B e t + e^t • geoKerProj B := by
  rw [shiftedPower, truncatedPower, geoKerProj, ← cfc_const_mul _ _ B (geo_cfc_cont hB _),
    ← cfc_add B _ _ (geo_cfc_cont hB _) (geo_cfc_cont hB _)]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> simp_all

private lemma truncatedPower_zero (B : Op I) (t : ℝ) : truncatedPower B 0 t = supportPower B t := by
  simp [truncatedPower, supportPower]

private lemma power_dominates_kernel {B : Op I} (hB : B.PosSemidef) {e : ℝ} (he : 0 < e)
    (t : ℝ) : e^t • geoKerProj B ≤ shiftedPower B e t := by
  rw [shiftedPower_decomp hB.isHermitian]
  exact le_add_of_nonneg_left ((geo_cfc_psd _ hB.isHermitian _ fun i => by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (add_nonneg (hB.eigenvalues_nonneg i) he.le) _).nonneg)

private lemma shiftedPower_tendsto {B : Op I} (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun e => shiftedPower B e t) (𝓝[>] (0 : ℝ)) (𝓝 (supportPower B t)) := by
  have h := (continuousAt_truncatedPower hB.isHermitian t).tendsto.add
    (((Real.continuous_rpow_const ht.le).tendsto 0).smul
      (tendsto_const_nhds (x := geoKerProj B)))
  rw [truncatedPower_zero, Real.zero_rpow ht.ne', zero_smul, add_zero] at h
  simp_rw [shiftedPower_decomp hB.isHermitian]
  exact h.mono_left nhdsWithin_le_nhds

private lemma neg_power_at_zero {t : ℝ} (ht : t < 0) :
    Tendsto (fun e : ℝ => e^t) (𝓝[>] (0 : ℝ)) atTop := by
  refine ((tendsto_rpow_atTop (neg_pos.mpr ht)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
  rw [Function.comp_apply, Real.inv_rpow he.le, ← Real.rpow_neg he.le, neg_neg]

end Shift

section States
variable {I : Type} [Fintype I] [DecidableEq I]

private def shiftedSandwich (A B : Op I) (e t : ℝ) : Op I :=
  geoRoot A * shiftedPower B e t * geoRoot A

private lemma shiftedSandwich_psd {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {e : ℝ} (he : 0 < e) (t : ℝ) : (shiftedSandwich A B e t).PosSemidef :=
  psd_conj (shiftedPower_psd hB he t) (geo_root_psd hA).isHermitian

private lemma shiftedSandwich_mono {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {e f t : ℝ} (he : 0 < e) (hef : e ≤ f) (ht : 0 ≤ t) :
    shiftedSandwich A B e t ≤ shiftedSandwich A B f t := by
  simpa only [shiftedSandwich, (geo_root_psd hA).isHermitian.eq] using
    sandwich_mono (geoRoot A) (shiftedPower_mono hB he hef ht)

private lemma shiftedSandwich_anti {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {e f t : ℝ} (he : 0 < e) (hef : e ≤ f) (ht : t ≤ 0) :
    shiftedSandwich A B f t ≤ shiftedSandwich A B e t := by
  simpa only [shiftedSandwich, (geo_root_psd hA).isHermitian.eq] using
    sandwich_mono (geoRoot A) (shiftedPower_anti hB he hef ht)

private lemma shiftedSandwich_tendsto {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (h : 0 < t ∨ SupportIncluded A B) :
    Tendsto (fun e => shiftedSandwich A B e t) (𝓝[>] (0 : ℝ))
      (𝓝 (geoRoot A * supportPower B t * geoRoot A)) := by
  rcases h with ht | hsup
  · exact (tendsto_const_nhds.mul (shiftedPower_tendsto hB ht)).mul tendsto_const_nhds
  · have hz := (ker_sandwich_zero_iff hA hB.isHermitian).mpr hsup
    have hc := ((continuousAt_const (y := geoRoot A)).mul
      (continuousAt_truncatedPower hB.isHermitian t)).mul (continuousAt_const (y := geoRoot A))
    -- The kernel term in the regularization vanishes between the two square roots.
    have ht : Tendsto (fun e => geoRoot A * truncatedPower B e t * geoRoot A)
        (𝓝[>] (0 : ℝ)) (𝓝 (geoRoot A * truncatedPower B 0 t * geoRoot A)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [truncatedPower_zero] at ht
    refine ht.congr' (Eventually.of_forall fun e => ?_)
    change geoRoot A * truncatedPower B e t * geoRoot A =
      geoRoot A * shiftedPower B e t * geoRoot A
    rw [shiftedPower_decomp hB.isHermitian, mul_add, add_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hz, smul_zero, add_zero]

private lemma shiftedSandwich_kernel_lower {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {e : ℝ} (he : 0 < e) (t : ℝ) :
    e^t • (geoRoot A * geoKerProj B * geoRoot A) ≤ shiftedSandwich A B e t := by
  simpa only [shiftedSandwich, (geo_root_psd hA).isHermitian.eq,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using
    sandwich_mono (geoRoot A) (power_dominates_kernel hB he t)

private lemma shiftedSandwich_trace_atTop {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hmiss : ¬ SupportIncluded A B) {t p : ℝ} (ht : t < 0) (hp : 0 < p) :
    Tendsto (fun e => (supportPower (shiftedSandwich A B e t) p).trace.re)
      (𝓝[>] (0 : ℝ)) atTop := by
  let L := geoRoot A * geoKerProj B * geoRoot A
  have hL := psd_conj (geo_ker_psd hB.isHermitian) (geo_root_psd hA).isHermitian
  have hLne : L ≠ 0 := (ker_sandwich_zero_iff hA hB.isHermitian).not.mpr hmiss
  let c := (supportPower L p).trace.re
  have hc : 0 < c := traceRe_pos (power_psd hL p) (power_ne_zero hL hLne p)
  have hdiv := ((tendsto_rpow_atTop hp).comp (neg_power_at_zero ht)).atTop_mul_const hc
  refine tendsto_atTop_mono' _ ?_ hdiv
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
  have he' : 0 ≤ e^t := Real.rpow_nonneg he.le _
  have hh := power_trace_mono (hL.smul he') (shiftedSandwich_psd hA hB he t)
    (shiftedSandwich_kernel_lower hA hB he t) hp
  simpa only [Function.comp_apply, power_scale hL he' hp, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, c, L] using hh

private lemma shiftedSandwich_trace_tendsto {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t p : ℝ} (hp : 0 < p) (h : 0 < t ∨ SupportIncluded A B) :
    Tendsto (fun e => (supportPower (shiftedSandwich A B e t) p).trace.re)
      (𝓝[>] (0 : ℝ)) (𝓝 (supportPower (geoRoot A * supportPower B t * geoRoot A) p).trace.re) := by
  let L := geoRoot A * supportPower B t * geoRoot A
  let S : Set (Op I) := {M | M.PosSemidef}
  have hL : L ∈ S := psd_conj (power_psd hB t) (geo_root_psd hA).isHermitian
  have hc : ContinuousOn (fun z : Op I => (supportPower z p).trace.re) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact geo_trace_cont.comp (continuous_power continuous_subtype_val (fun z => z.2) hp)
  have ht : Tendsto (fun e => shiftedSandwich A B e t) (𝓝[>] (0 : ℝ)) (𝓝[S] L) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨shiftedSandwich_tendsto hA hB h, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    exact shiftedSandwich_psd hA hB he t
  exact (hc L hL).tendsto.comp ht

private lemma root_trace_eq {A : Op I} (hA : A.PosSemidef) (M : Op I) :
    (geoRoot A * M * geoRoot A).trace.re = (A * M).trace.re := by
  rw [Matrix.trace_mul_cycle, geo_root_sq hA]

private lemma shiftedSandwich_continuous {X : Type*} [TopologicalSpace X] {A B : X → Op I}
    (hA : Continuous A) (hB : Continuous B) (hpA : ∀ x, (A x).PosSemidef)
    (hpB : ∀ x, (B x).PosSemidef) {e : ℝ} (he : 0 < e) (t : ℝ) :
    Continuous (fun x => shiftedSandwich (A x) (B x) e t) := by
  have hR : Continuous (fun x => geoRoot (A x)) :=
    cfc_cont_of_cont hA hpA _ Real.continuous_sqrt.continuousOn
  exact (hR.mul (continuous_shiftedPower hB hpB he t)).mul hR

private lemma limit_iSup_pos {f : ℝ → EReal} {L : EReal} (hf : AntitoneOn f (Ioi 0))
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)) : L = ⨆ e : Ioi (0 : ℝ), f e := by
  rw [← liminf_eq_iSup_pos hf]
  exact h.liminf_eq.symm

private def petzReg (a e : ℝ) (A B : Op I) : EReal :=
  renyiLog a ((shiftedSandwich (supportPower A a) B e (1-a)).trace.re)

private lemma petz_eq_iSup {a : ℝ} (ha1 : a ≠ 1) {A B : Op I}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    petzD a A B = ⨆ e : Ioi (0 : ℝ), petzReg a e A B := by
  let P := supportPower A a
  have hP : P.PosSemidef := power_psd hA a
  have hs : SupportIncluded P B ↔ SupportIncluded A B := by
    unfold SupportIncluded P
    rw [ker_power hA]
  have hm : AntitoneOn (fun e => petzReg a e A B) (Ioi 0) := by
    intro e he f _ hef
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact renyiLog_anti h (traceRe_mono (shiftedSandwich_mono hP hB he hef (by linarith)))
    · exact renyiLog_mono h (traceRe_mono (shiftedSandwich_anti hP hB he hef (by linarith)))
  apply limit_iSup_pos hm
  unfold petzD
  split_ifs with h
  · have ht := shiftedSandwich_trace_atTop hP hB (hs.not.mpr h.2)
      (t := 1-a) (p := 1) (by linarith [h.1]) zero_lt_one
    have hh : ∀ᶠ e in 𝓝[>] (0 : ℝ),
        supportPower (shiftedSandwich P B e (1-a)) 1 = shiftedSandwich P B e (1-a) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
      exact power_one (shiftedSandwich_psd hP hB he _)
    exact (renyiLog_atTop h.1).comp (ht.congr' (hh.mono fun _ he => congrArg (fun M : Op I => M.trace.re) he))
  · have hc : 0 < 1-a ∨ SupportIncluded P B := by
      rcases lt_or_gt_of_ne ha1 with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (hs.mpr (by tauto))
    have ht := (geo_trace_cont.tendsto _).comp (shiftedSandwich_tendsto hP hB hc)
    rw [root_trace_eq hP (supportPower B (1-a))] at ht
    exact (renyiLog_continuous a).tendsto _ |>.comp ht

private def sandReg (a e : ℝ) (A B : Op I) : EReal :=
  renyiLog a ((supportPower (shiftedSandwich A B e ((1-a)/a)) a).trace.re)

private lemma sand_eq_iSup {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {A B : Op I}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sandwichedD a A B = ⨆ e : Ioi (0 : ℝ), sandReg a e A B := by
  let t : ℝ := (1-a)/a
  have hm : AntitoneOn (fun e => sandReg a e A B) (Ioi 0) := by
    intro e he f hf hef
    have he' := shiftedSandwich_psd hA hB he t
    have hf' := shiftedSandwich_psd hA hB hf t
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact renyiLog_anti h (power_trace_mono he' hf'
        (shiftedSandwich_mono hA hB he hef (div_nonneg (by linarith) ha.le)) ha)
    · exact renyiLog_mono h (power_trace_mono hf' he'
        (shiftedSandwich_anti hA hB he hef (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)) ha)
  apply limit_iSup_pos hm
  unfold sandwichedD
  split_ifs with h
  · exact (renyiLog_atTop h.1).comp (shiftedSandwich_trace_atTop hA hB h.2
      (div_neg_of_neg_of_pos (by linarith [h.1]) ha) ha)
  · have hc : 0 < t ∨ SupportIncluded A B := by
      rcases lt_or_gt_of_ne ha1 with hh | hh
      · exact Or.inl (div_pos (by linarith) ha)
      · exact Or.inr (by tauto)
    let s : ℝ := (1-a)/(2*a)
    have hpow : supportPower B s * supportPower B s = supportPower B t := by
      rw [power_mul hB, show s+s = t by dsimp [s,t]; field_simp; ring]
    have htr := sand_trace_eq hA (power_psd hB s).isHermitian a
    rw [hpow] at htr
    change Tendsto (fun e => sandReg a e A B) (𝓝[>] (0 : ℝ))
      (𝓝 (renyiLog a ((supportPower (supportPower B s * A * supportPower B s) a).trace.re)))
    rw [htr]
    exact (renyiLog_continuous a).tendsto _ |>.comp (shiftedSandwich_trace_tendsto hA hB ha hc)

end States

section Geometric
variable {I : Type} [Fintype I] [DecidableEq I]

private def geoReg (a e : ℝ) (A B : Op I) : EReal :=
  let T := shift B e
  let S := supportPower T (-1/2 : ℝ)
  renyiLog a ((T * supportPower (S * A * S) a).trace.re)

private lemma geo_invShift_eq_power (B : Op I) (e : ℝ) :
    geoInvShift B e = shiftedPower B e (-1) := by
  unfold geoInvShift shiftedPower
  exact cfc_congr fun _ _ => (Real.rpow_neg_one _).symm

private lemma cfc_neg_power_anti {A B : Op I} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    cfc (fun x : ℝ => x^t) B ≤ cfc (fun x : ℝ => x^t) A := by
  rw [← CFC.rpow_eq_cfc_real hB.posSemidef.nonneg, ← CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,
    ← show (-1 : ℝ) * (-t) = t by ring,
    ← CFC.rpow_rpow B (-1) (-t) (by norm_num) hB.isStrictlyPositive,
    ← CFC.rpow_rpow A (-1) (-t) (by norm_num) hA.isStrictlyPositive]
  exact CFC.rpow_le_rpow ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (CStarAlgebra.rpow_neg_one_le_rpow_neg_one hAB hA.isStrictlyPositive)

private lemma cfc_pos_power_mono {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc (fun x : ℝ => x^t) A ≤ cfc (fun x : ℝ => x^t) B := by
  rw [← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real hB.nonneg]
  exact CFC.rpow_le_rpow ht hAB

private lemma geo_eq_iSup {a : ℝ} (ha : (0 < a ∧ a < 1) ∨ (1 < a ∧ a ≤ 2)) {A B : Op I}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    geometricD a A B = ⨆ e : Ioi (0 : ℝ), geoReg a e A B := by
  change liminf (fun e => geoReg a e A B) (𝓝[>] (0 : ℝ)) = _
  apply liminf_eq_iSup_pos
  intro e he f hf hef
  let C (s : ℝ) := geoAug A (geoInvShift B s)
  have hC (s : ℝ) (hs : 0 < s) : (C s).PosDef := geo_aug_pd hA (geo_invShift_pd hB hs)
  have hCe : C f ≤ C e := by
    change geoRoot A * geoInvShift B f * geoRoot A + geoKerProj A ≤
      geoRoot A * geoInvShift B e * geoRoot A + geoKerProj A
    apply add_le_add_left
    simpa only [shiftedSandwich, geo_invShift_eq_power] using
      (shiftedSandwich_anti hA hB he hef (t := -1) (by norm_num))
  have hReg (s : ℝ) (hs : 0 < s) : geoReg a s A B =
      renyiLog a ((A * cfc (fun x : ℝ => x^(a-1)) (C s)).trace.re) := by
    unfold geoReg
    rw [show shift B s = B + (s : ℂ) • 1 by rfl]
    dsimp only
    have hh := geo_trace_regular hA hB hs (a-1)
    dsimp only at hh
    rw [show 1+(a-1) = a by ring] at hh
    rw [hh]
  change geoReg a f A B ≤ geoReg a e A B
  rw [hReg f hf, hReg e he]
  rcases ha with h | h
  · exact renyiLog_anti h.2 (traceProd_mono hA (cfc_neg_power_anti (hC f hf) (hC e he) hCe
      ⟨by linarith [h.1], by linarith [h.2]⟩))
  · exact renyiLog_mono h.1 (traceProd_mono hA (cfc_pos_power_mono (hC f hf).posSemidef
      (hC e he).posSemidef hCe ⟨by linarith [h.1], by linarith [h.2]⟩))

end Geometric

section Continuity
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private lemma state_first_cont : Continuous (fun x : StatePair I => x.1.1) :=
  continuous_fst.comp continuous_subtype_val

omit [DecidableEq I] in
private lemma state_second_cont : Continuous (fun x : StatePair I => x.1.2) :=
  continuous_snd.comp continuous_subtype_val

private lemma petz_lsc {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    LowerSemicontinuous (fun x : StatePair I => petzD a x.1.1 x.1.2) := by
  simp_rw [fun x : StatePair I => petz_eq_iSup ha1 x.2.1 x.2.2]
  apply lowerSemicontinuous_iSup
  intro e
  apply Continuous.lowerSemicontinuous
  exact (renyiLog_continuous a).comp (geo_trace_cont.comp
    (shiftedSandwich_continuous (continuous_power state_first_cont (fun x => x.2.1) ha)
      state_second_cont (fun x => power_psd x.2.1 a) (fun x => x.2.2) e.2 _))

private lemma sand_lsc {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    LowerSemicontinuous (fun x : StatePair I => sandwichedD a x.1.1 x.1.2) := by
  simp_rw [fun x : StatePair I => sand_eq_iSup ha ha1 x.2.1 x.2.2]
  apply lowerSemicontinuous_iSup
  intro e
  apply Continuous.lowerSemicontinuous
  exact (renyiLog_continuous a).comp (geo_trace_cont.comp
    (continuous_power (shiftedSandwich_continuous state_first_cont state_second_cont
      (fun x => x.2.1) (fun x => x.2.2) e.2 _)
      (fun x => shiftedSandwich_psd x.2.1 x.2.2 e.2 _) ha))

private lemma geo_lsc {a : ℝ} (ha : (0 < a ∧ a < 1) ∨ (1 < a ∧ a ≤ 2)) :
    LowerSemicontinuous (fun x : StatePair I => geometricD a x.1.1 x.1.2) := by
  have ha0 : 0 < a := ha.elim And.left fun h => zero_lt_one.trans h.1
  simp_rw [fun x : StatePair I => geo_eq_iSup ha x.2.1 x.2.2]
  apply lowerSemicontinuous_iSup
  intro e
  apply Continuous.lowerSemicontinuous
  let S (x : StatePair I) := shiftedPower x.1.2 e (-1/2)
  have hS : Continuous S := continuous_shiftedPower state_second_cont (fun x => x.2.2) e.2 _
  have hT : Continuous (fun x : StatePair I => shift x.1.2 e) :=
    state_second_cont.add continuous_const
  have hp (x : StatePair I) : (S x * x.1.1 * S x).PosSemidef :=
    psd_conj x.2.1 (shiftedPower_psd x.2.2 e.2 (-1/2)).isHermitian
  have hh : Continuous (fun x : StatePair I => geoReg a e x.1.1 x.1.2) := by
    have h' := (renyiLog_continuous a).comp (geo_trace_cont.comp
      (hT.mul (continuous_power ((hS.mul state_first_cont).mul hS) hp ha0)))
    refine h'.congr fun x => ?_
    unfold geoReg
    dsimp only
    rw [shiftedPower_eq x.2.2 e.2]
    rfl
  exact hh

end Continuity

theorem solution {I : Type} [Fintype I] [Nonempty I]
    {J : Type} [Fintype J] [Nonempty J] (alpha : ℝ) :
    (((0 < alpha ∧ alpha < 1) ∨ (1 < alpha ∧ alpha ≤ 2)) →
        LowerSemicontinuous (pairD (I := I) (J := J) (petzD alpha)) ∧
        LowerSemicontinuous (pairD (I := I) (J := J) (geometricD alpha))) ∧
      (((1/2 ≤ alpha ∧ alpha < 1) ∨ 1 < alpha) →
        LowerSemicontinuous (pairD (I := I) (J := J) (sandwichedD alpha))) := by
  constructor
  · intro h
    have h0 : 0 < alpha := h.elim And.left fun h' => zero_lt_one.trans h'.1
    have h1 : alpha ≠ 1 := h.elim (fun h' => h'.2.ne) (fun h' => h'.1.ne')
    exact ⟨pair_lsc _ (petz_lsc h0 h1), pair_lsc _ (geo_lsc h)⟩
  · intro h
    have h0 : 0 < alpha := h.elim (fun h' => (by norm_num : (0 : ℝ) < 1/2).trans_le h'.1)
      (fun h' => zero_lt_one.trans h')
    have h1 : alpha ≠ 1 := h.elim (fun h' => h'.2.ne) (fun h' => h'.ne')
    exact pair_lsc _ (sand_lsc h0 h1)
