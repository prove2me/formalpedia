-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P23.golden_thompson_family
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:02:32.260875+00:00
-- url     : https://prove2.me/submissions/29c38191-3b93-4aaf-9044-b30e966804fb

import Definitions.hex_ec.hex_84.Def_QAlgorithms_Papers_Independent_Next46_P23
import Theorems.hex_38.hex_85.Thm_QuantumLinearAlgebra_sorted_svd_of_finrank_le

noncomputable section

open Filter Matrix NormedSpace Set Unitary Complex.HadamardThreeLines
open scoped BigOperators ENNReal Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open QAlgorithms.Papers.Independent.Information100.P50 (schattenNorm)
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)

namespace GoldenThompsonFamily

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

local instance : NormedAlgebra ℚ (Mat I) := .restrictScalars ℚ ℂ _

private def scaledExp (t : ℝ) (A : Mat I) : Mat I := exp (t • A)

omit [Nonempty I] in
private lemma scaledExp_complex (t : ℝ) (A : Mat I) :
    scaledExp t A = exp ((t : ℂ) • A) := rfl

omit [Nonempty I] in
private lemma scaledExp_psd (t : ℝ) {A : Mat I} (hA : A.IsHermitian) :
    (scaledExp t A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((IsSelfAdjoint.all t).smul hA.isSelfAdjoint).exp_nonneg

omit [Nonempty I] in
private lemma scaledExp_add (x y : ℝ) (A : Mat I) :
    scaledExp (x + y) A = scaledExp x A * scaledExp y A := by
  simp only [scaledExp, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left x).smul_right y)

omit [Nonempty I] in
private lemma scaledExp_cfc (t : ℝ) {A : Mat I} (hA : A.IsHermitian) :
    scaledExp t A = cfc (fun z : ℝ => Real.exp (t * z)) A := by
  rw [scaledExp, ← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all t).smul hA.isSelfAdjoint)]
  exact (cfc_comp_smul t Real.exp A (ha := hA.isSelfAdjoint)).symm

omit [Nonempty I] in
private lemma supportPower_eq_cfc (X : Mat I) {r : ℝ} (hr : 0 < r) :
    supportPower X r = cfc (fun x : ℝ => x ^ r) X := by
  apply cfc_congr
  intro x _
  by_cases h : x = 0
  · simp [h, Real.zero_rpow hr.ne']
  · simp [h]

private lemma supportPower_nat {X : Mat I} (hX : X.PosSemidef) {n : ℕ} (hn : 0 < n) :
    supportPower X (n : ℝ) = X ^ n := by
  rw [supportPower_eq_cfc _ (Nat.cast_pos.mpr hn)]
  simp only [Real.rpow_natCast]
  exact cfc_pow_id X n (ha := hX.isHermitian.isSelfAdjoint)

private lemma schatten_pow {p : ℝ} (hp : 0 < p) (X : Mat I) :
    schattenNorm (ENNReal.ofReal p) X ^ p = (supportPower (Xᴴ * X) (p / 2)).trace.re := by
  have hp₂ : 0 < p / 2 := by positivity
  have hC : (cfc (fun x : ℝ => x ^ (p / 2)) (Xᴴ * X)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp <| cfc_nonneg fun x hx =>
      Real.rpow_nonneg (spectrum_nonneg_of_nonneg (posSemidef_conjTranspose_mul_self X).nonneg hx) _
  have htr := (Complex.nonneg_iff.mp hC.trace_nonneg).1
  rw [schattenNorm, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    supportPower_eq_cfc _ hp₂]
  change (((cfc (fun x : ℝ => x ^ (p / 2)) (Xᴴ * X)).trace.re) ^ (1 / p)) ^ p = _
  rw [← Real.rpow_mul htr, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private def sandwich (A B : Mat I) (t : ℝ) : Mat I :=
    scaledExp t A * scaledExp (2 * t) B * scaledExp t A

private lemma sandwich_psd {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (sandwich A B t).PosSemidef := by
  have h := (scaledExp_psd (2 * t) hB).mul_mul_conjTranspose_same (scaledExp t A)
  rwa [(scaledExp_psd t hA).isHermitian.eq] at h

private lemma gram_eq_sandwich {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (scaledExp t B * scaledExp t A)ᴴ * (scaledExp t B * scaledExp t A) = sandwich A B t := by
  rw [conjTranspose_mul, (scaledExp_psd t hA).isHermitian.eq,
    (scaledExp_psd t hB).isHermitian.eq, sandwich, two_mul, scaledExp_add]
  simp only [mul_assoc]

private def family (A B : Mat I) (p : ℝ) : ℝ :=
    schattenNorm (ENNReal.ofReal p) (scaledExp p⁻¹ B * scaledExp p⁻¹ A) ^ p

private lemma family_eq_trace {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p : ℝ} (hp : 0 < p) :
    family A B p = (supportPower (sandwich A B p⁻¹) (p / 2)).trace.re := by
  rw [family, schatten_pow hp, gram_eq_sandwich hA hB]

omit [Nonempty I] in
private lemma unitary_svd (X : Mat I) :
    ∃ (U V : Matrix.unitaryGroup I ℂ) (s : I → ℝ),
      (∀ i, 0 ≤ s i) ∧ X = (U : Mat I) * diagonal (fun i => (s i : ℂ)) * star (V : Mat I) := by
  obtain ⟨b, c, s, hs, _, hX⟩ :=
    QuantumLinearAlgebra.sorted_svd_of_finrank_le (toEuclideanLin X) le_rfl
  let e : I ≃ Fin (Module.finrank ℂ (EuclideanSpace ℂ I)) :=
    Fintype.equivFinOfCardEq (finrank_euclideanSpace (ι := I) (𝕜 := ℂ)).symm
  let std := EuclideanSpace.basisFun I ℂ
  let U : Matrix.unitaryGroup I ℂ :=
    ⟨std.toBasis.toMatrix (c.reindex e.symm).toBasis,
      std.toMatrix_orthonormalBasis_mem_unitary (c.reindex e.symm)⟩
  let V : Matrix.unitaryGroup I ℂ :=
    ⟨std.toBasis.toMatrix (b.reindex e.symm).toBasis,
      std.toMatrix_orthonormalBasis_mem_unitary (b.reindex e.symm)⟩
  refine ⟨U, V, s ∘ e, fun i => hs (e i), ?_⟩
  have heq : X * (V : Mat I) = (U : Mat I) * diagonal (fun i => (s (e i) : ℂ)) := by
    apply Matrix.ext
    intro i j
    rw [mul_diagonal, mul_apply]
    have hj := congrArg (fun v : EuclideanSpace ℂ I => v.ofLp i) (hX (e j))
    simpa [U, V, std, Matrix.mul_apply, Matrix.mul_diagonal, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_repr,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
  have hcancel := congrArg (fun Y : Mat I => Y * star (V : Mat I)) heq
  simpa only [Function.comp_apply, mul_assoc, ← Unitary.coe_star, coe_mul_star_self, mul_one] using hcancel

private def diagAlg : (I → ℂ) →⋆ₐ[ℂ] Mat I :=
  { diagonalAlgHom (n := I) (α := ℂ) ℂ with
    map_star' := fun d => (diagonal_conjTranspose d).symm }

omit [Nonempty I] in
private lemma cfc_diag_real (f : ℝ → ℝ) (r : I → ℝ) :
    cfc f (diagonal fun i => (r i : ℂ)) = diagonal (fun i => (f (r i) : ℂ)) := by
  let ψ : (I → ℂ) →⋆ₐ[ℂ] Mat I := diagAlg
  let d : I → ℂ := fun i => r i
  have hd : IsSelfAdjoint d := by ext i; simp [d, Pi.star_apply]
  let g : ℂ → ℂ := fun z => f z.re
  have hcont : ContinuousOn g (⋃ i, spectrum ℂ (d i)) := by
    refine ((Set.finite_range d).continuousOn g).mono ?_
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hsub : spectrum ℂ (d i) ⊆ {d i} := CFC.spectrum_algebraMap_subset (d i)
    exact ⟨i, (Set.mem_singleton_iff.mp (hsub hi)).symm⟩
  have hψ : Continuous ψ := ψ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  change cfc f (ψ d) = ψ (fun i => (f (r i) : ℂ))
  rw [cfc_real_eq_complex f (hd.map ψ)]
  change cfc g (ψ d) = _
  rw [← ψ.map_cfc g d (by rwa [Pi.spectrum_eq]) hψ hd.isStarNormal (hd.map ψ).isStarNormal]
  congr 1
  rw [cfc_map_pi (S := ℂ) g d hcont hd.isStarNormal (fun i => by infer_instance)]
  ext i
  simpa [g, d] using cfc_algebraMap (A := ℂ) (d i) g

/-- The finite Schatten norm as the ℓp norm of the singular values. -/
private lemma schatten_factor {p : ℝ} (hp : 0 < p) (U V : Matrix.unitaryGroup I ℂ)
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    schattenNorm (ENNReal.ofReal p)
      ((U : Mat I) * diagonal (fun i => (s i : ℂ)) * star (V : Mat I)) =
      (∑ i, s i ^ p) ^ (1 / p) := by
  let D : Mat I := diagonal (fun i => (s i : ℂ))
  let R : Mat I := diagonal (fun i => ((s i ^ (2 : ℕ) : ℝ) : ℂ))
  let X : Mat I := (U : Mat I) * D * star (V : Mat I)
  have hD : star D = D := by simp [D, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
  have hDD : D * D = R := by simp [D, R, diagonal_mul_diagonal, pow_two]
  let φ := Unitary.conjStarAlgAut ℂ (Mat I) V
  have hGram : Xᴴ * X = φ R := by
    change star X * X = φ R
    simp only [X, φ, star_mul, star_star, conjStarAlgAut_apply, hD]
    calc
      _ = (V : Mat I) * (D * D) * star (V : Mat I) := by
        simp only [mul_assoc, ← mul_assoc (star (U : Mat I)) (U : Mat I), coe_star_mul_self, one_mul]
      _ = _ := by rw [hDD]
  let f : ℝ → ℝ := fun t => t ^ (p / 2)
  have hR : IsSelfAdjoint R := by
    change star R = R
    simp [R, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
  have hφ : Continuous φ := φ.toStarAlgHom.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcf := φ.toStarAlgHom.map_cfc f R
    ((R.finite_real_spectrum).continuousOn f) hφ hR (hR.map φ.toStarAlgHom)
  unfold schattenNorm
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  change ((cfc f (Xᴴ * X)).trace.re) ^ (1 / p) = _
  rw [hGram]
  change ((cfc f (φ.toStarAlgHom R)).trace.re) ^ (1 / p) = _
  rw [← hcf]
  change (((V : Mat I) * cfc f R * star (V : Mat I)).trace.re) ^ (1 / p) = _
  rw [Matrix.trace_mul_comm, ← mul_assoc, coe_star_mul_self, one_mul]
  rw [show cfc f R = diagonal (fun i => (f (s i ^ (2 : ℕ)) : ℂ)) from
    cfc_diag_real f (fun i => s i ^ (2 : ℕ)), trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re, f]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hs i)]
  congr 1
  ring

omit [Nonempty I] in
private lemma sum_norm_row_sq (U : Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ j, ‖(U : Mat I) i j‖ ^ 2 = 1 := by
  have h := congrArg (fun X : Mat I => (X i i).re) (Unitary.coe_mul_star_self U)
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, Complex.re_sum,
    Complex.mul_conj, Complex.sq_norm] using h

private lemma sum_norm_col_sq (U : Matrix.unitaryGroup I ℂ) (j : I) :
    ∑ i, ‖(U : Mat I) i j‖ ^ 2 = 1 := by
  simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose] using sum_norm_row_sq (star U) j

/-- Taking the ordinary diagonal is contractive from the Schatten norm to ℓp.
The weights are averages of squared row and column entries of the two unitaries. -/
private lemma diag_pow_le {p : ℝ} (hp : 1 ≤ p) (U V : Matrix.unitaryGroup I ℂ)
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i, ‖((U : Mat I) * diagonal (fun j => (s j : ℂ)) * (V : Mat I)) i i‖ ^ p ≤
      ∑ j, s j ^ p := by
  let w : I → I → ℝ := fun i j => (‖(U : Mat I) i j‖ ^ 2 + ‖(V : Mat I) j i‖ ^ 2) / 2
  have hw (i j : I) : 0 ≤ w i j := by dsimp [w]; positivity
  have hwrow (i : I) : ∑ j, w i j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_row_sq, sum_norm_col_sq]
    norm_num
  have hwcol (j : I) : ∑ i, w i j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_col_sq, sum_norm_row_sq]
    norm_num
  calc
    _ ≤ ∑ i, ∑ j, w i j * s j ^ p := by
      apply Finset.sum_le_sum
      intro i _
      have hdiag : ‖((U : Mat I) * diagonal (fun j => (s j : ℂ)) * (V : Mat I)) i i‖ ≤
          ∑ j, w i j * s j := by
        rw [mul_apply]
        simp only [mul_diagonal]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs j)]
        rw [mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hs j)
        dsimp [w]
        nlinarith [sq_nonneg (‖(U : Mat I) i j‖ - ‖(V : Mat I) j i‖)]
      refine (Real.rpow_le_rpow (norm_nonneg _) hdiag (zero_le_one.trans hp)).trans ?_
      simpa only [smul_eq_mul] using (convexOn_rpow hp).map_sum_le
        (t := Finset.univ) (w := w i) (p := s) (fun j _ => hw i j) (hwrow i) (fun j _ => hs j)
    _ = _ := by rw [Finset.sum_comm]; simp [← Finset.sum_mul, hwcol]

omit [Nonempty I] in
private lemma norm_diag_le (X : Mat I) (i : I) : ‖X i i‖ ≤ ‖X‖ := by
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 (Pi.single i 1)
  let T := toEuclideanCLM (n := I) (𝕜 := ℂ) X
  have hxi : ‖x‖ = 1 := by simp [x]
  calc
    ‖X i i‖ = ‖(T x).ofLp i‖ := by
      simp [T, x, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct]
    _ ≤ ‖T x‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖X‖ := by
      simpa only [T, hxi, mul_one, l2_opNorm_toEuclideanCLM] using T.le_opNorm x

private def unitaryPhase {A : Mat I} (hA : A.IsHermitian) (t : ℝ) : unitaryGroup I ℂ :=
  selfAdjoint.expUnitary ⟨t • A, (IsSelfAdjoint.all t).smul hA.isSelfAdjoint⟩

omit [Nonempty I] in
private lemma complexExp_split {A : Mat I} (hA : A.IsHermitian) (z : ℂ) :
    exp (z • A) = (unitaryPhase hA z.im : Mat I) * exp ((z.re : ℂ) • A) ∧
    exp (z • A) = exp ((z.re : ℂ) • A) * (unitaryPhase hA z.im : Mat I) := by
  have hphase : (unitaryPhase hA z.im : Mat I) = exp (((z.im : ℂ) * Complex.I) • A) := by
    change exp (Complex.I • ((z.im : ℂ) • A)) = _
    rw [smul_smul, mul_comm Complex.I]
  rw [hphase]
  have hc := ((Commute.refl A).smul_left ((z.im : ℂ) * Complex.I)).smul_right (z.re : ℂ)
  constructor
  · rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, add_comm, Complex.re_add_im]
  · rw [← NormedSpace.exp_add_of_commute hc.symm, ← add_smul, Complex.re_add_im]

/-- The scalar weights are kept zero on any vanishing singular values. -/
private def weight (s : ℝ) (z : ℂ) : ℂ :=
  if s = 0 then 0 else Complex.exp ((Real.log s : ℂ) * z)

private lemma differentiable_weight (s : ℝ) : Differentiable ℂ (weight s) := by
  change Differentiable ℂ (fun z => if s = 0 then 0 else Complex.exp ((Real.log s : ℂ) * z))
  by_cases hs : s = 0
  · simpa only [if_pos hs] using (differentiable_const (c := (0 : ℂ)) : Differentiable ℂ (fun _ : ℂ => (0 : ℂ)))
  simp only [if_neg hs]
  fun_prop

private lemma norm_weight (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.re) :
    ‖weight s z‖ = s ^ z.re := by
  by_cases h : s = 0
  · simp [weight, h, Real.zero_rpow hz.ne']
  rw [weight, if_neg h, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Real.rpow_def_of_pos (lt_of_le_of_ne hs (Ne.symm h))]

private lemma weight_real (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 < t) :
    weight s t = (s ^ t : ℝ) := by
  by_cases h : s = 0
  · simp [weight, h, Real.zero_rpow ht.ne']
  rw [weight, if_neg h, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos (lt_of_le_of_ne hs (Ne.symm h))]

private lemma norm_weight_re (s : ℝ) (z : ℂ) : ‖weight s z‖ = ‖weight s (z.re : ℂ)‖ := by
  by_cases h : s = 0
  · simp [weight, h]
  simp [weight, h, Complex.norm_exp, Complex.mul_re]

omit [DecidableEq I] [Nonempty I] in
private lemma sum_weighted_le {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    (s d : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i) :
    let w (i : I) := ‖weight (s i) ((q * (1 - p⁻¹) : ℝ) : ℂ)‖
    ∑ i, w i * d i ≤ (∑ i, s i ^ q) ^ (1 - p⁻¹) * (∑ i, d i ^ p) ^ p⁻¹ := by
  intro w
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simp only [inv_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw : w i ≤ 1 := by
      by_cases h : s i = 0 <;> simp [w, weight, h]
    simpa using mul_le_mul_of_nonneg_right hw (hd i)
  · let r := p.conjExponent
    have hpr : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp'
    have hr : r⁻¹ = 1 - p⁻¹ := by linarith [hpr.inv_add_inv_eq_one]
    have hqr : 0 < q * (1 - p⁻¹) := by rw [← hr]; positivity [hpr.symm.lt]
    have hw (i : I) : w i ^ r = s i ^ q := by
      dsimp [w]
      rw [norm_weight _ (hs i) _ (by simpa using hqr), Complex.ofReal_re,
        ← Real.rpow_mul (hs i), ← hr, mul_assoc, inv_mul_cancel₀ hpr.symm.ne_zero, mul_one]
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpr.symm
      (f := w) (g := d) (fun i _ => norm_nonneg _) (fun i _ => hd i)
    simpa only [hw, one_div, hr] using hh

set_option maxHeartbeats 1200000 in
/-- Interpolation between the unitary boundary and a Schatten `p` boundary. -/
private lemma scaled_schatten_interp {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) :
    schattenNorm (ENNReal.ofReal q) (scaledExp q⁻¹ B * scaledExp q⁻¹ A) ^ q ≤
    schattenNorm (ENNReal.ofReal p) (scaledExp p⁻¹ B * scaledExp p⁻¹ A) ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq₀ : 0 < q := hp₀.trans hpq
  let θ := p / q
  have hθ₀ : 0 < θ := div_pos hp₀ hq₀
  have hθ₁ : θ < 1 := (div_lt_one hq₀).mpr hpq
  let G (z : ℂ) := exp ((z / (p : ℂ)) • B) * exp ((z / (p : ℂ)) • A)
  have hG : Differentiable ℂ G := by
    have hs : Differentiable ℂ (fun z : ℂ => z / (p : ℂ)) := by fun_prop
    exact ((differentiable_exp_smul_const ℂ B).comp hs).mul
      ((differentiable_exp_smul_const ℂ A).comp hs)
  have hGreal (x : ℝ) : G (x : ℂ) = scaledExp (x / p) B * scaledExp (x / p) A := by
    simp only [G, scaledExp_complex, Complex.ofReal_div]
  have hG0 : G 0 = 1 := by simp [G]
  have hG1 : G 1 = scaledExp p⁻¹ B * scaledExp p⁻¹ A := by
    simpa only [Complex.ofReal_one, one_div] using hGreal 1
  have hGθ : G (θ : ℂ) = scaledExp q⁻¹ B * scaledExp q⁻¹ A := by
    rw [hGreal, show θ / p = q⁻¹ by dsimp [θ]; field_simp]
  have hsplit (z : ℂ) : ∃ L R : unitaryGroup I ℂ,
      G z = (L : Mat I) * G (z.re : ℂ) * (R : Mat I) := by
    let w := z / (p : ℂ)
    have hw : (w.re : ℂ) = (z.re : ℂ) / (p : ℂ) := by
      simp [w, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    refine ⟨unitaryPhase hB w.im, unitaryPhase hA w.im, ?_⟩
    change exp (w • B) * exp (w • A) = _
    rw [(complexExp_split hB w).1, (complexExp_split hA w).2, hw]
    simp only [G, mul_assoc]
  obtain ⟨U, V, s, hs, hS⟩ := unitary_svd (G (θ : ℂ))
  let M := ∑ i, s i ^ q
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _
  have hMq : schattenNorm (ENNReal.ofReal q) (G (θ : ℂ)) ^ q = M := by
    rw [hS, schatten_factor hq₀ U V s hs]
    change (M ^ (1 / q)) ^ q = M
    rw [← Real.rpow_mul hM₀, one_div, inv_mul_cancel₀ hq₀.ne', Real.rpow_one]
  rw [← hGθ, hMq, ← hG1]
  rcases eq_or_lt_of_le hM₀ with hzero | hM
  · rw [← hzero]
    obtain ⟨U', V', d, hd, hD⟩ := unitary_svd (G 1)
    rw [hD, schatten_factor hp₀ U' V' d hd]
    exact Real.rpow_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hd i) _) _) _
  let H (z : ℂ) : Mat I := (star U : unitaryGroup I ℂ) * G z * (V : Mat I)
  let k (z : ℂ) := (q : ℂ) * (1 - z / (p : ℂ))
  let f (z : ℂ) := ∑ i, weight (s i) (k z) * H z i i
  have hH : Differentiable ℂ H := ((differentiable_const (↑(star U) : Mat I)).mul hG).mul
    (differentiable_const (V : Mat I))
  have hk : Differentiable ℂ k := by dsimp [k]; fun_prop
  have hf : Differentiable ℂ f := by
    apply Differentiable.fun_sum
    intro i _
    let e := (Matrix.entryLinearMap (R := ℂ) (α := ℂ) i i).toContinuousLinearMap
    exact ((differentiable_weight (s i)).comp hk).mul (e.differentiable.comp hH)
  have hkre (z : ℂ) : ((k z).re : ℂ) = k (z.re : ℂ) := by
    simp [k, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.sub_re]
  have hbound (z : ℂ) : ‖f z‖ ≤ ∑ i, ‖weight (s i) (k z)‖ * ‖G (z.re : ℂ)‖ := by
    obtain ⟨L, R, hLR⟩ := hsplit z
    have hnorm : ‖H z‖ = ‖G (z.re : ℂ)‖ := by
      simp only [H, hLR, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, ← hnorm]
    exact mul_le_mul_of_nonneg_left (norm_diag_le _ _) (norm_nonneg _)
  have hBdd : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    let b (x : ℝ) := ∑ i, ‖weight (s i) (k (x : ℂ))‖ * ‖G (x : ℂ)‖
    have hb : Continuous b := by
      apply continuous_finsetSum
      intro i _
      exact (((differentiable_weight (s i)).continuous.comp hk.continuous).comp
        Complex.continuous_ofReal).norm.mul (hG.continuous.comp Complex.continuous_ofReal).norm
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hb.continuousOn
    refine ⟨m, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (hbound z).trans ?_
    simp_rw [norm_weight_re _ (k z), hkre]
    exact hm ⟨z.re, hz, rfl⟩
  have hleft (z : ℂ) (hz : z.re ∈ ({0} : Set ℝ)) : ‖f z‖ ≤ M := by
    have hz' : z.re = 0 := hz
    have hkz : (k z).re = q := by
      simpa [hz', k] using congrArg Complex.re (hkre z)
    have h := hbound z
    simp_rw [norm_weight _ (hs _) _ (hkz.symm ▸ hq₀), hkz, hz', Complex.ofReal_zero, hG0,
      norm_one, mul_one] at h
    exact h
  let P := schattenNorm (ENNReal.ofReal p) (G 1)
  have hright (z : ℂ) (hz : z.re ∈ ({1} : Set ℝ)) : ‖f z‖ ≤ M ^ (1 - p⁻¹) * P := by
    have hz' : z.re = 1 := hz
    obtain ⟨L, R, hLR⟩ := hsplit z
    obtain ⟨U', V', d, hd, hD⟩ := unitary_svd (G 1)
    have hform : H z = ((star U * L * U' : unitaryGroup I ℂ) : Mat I) *
        diagonal (fun i => (d i : ℂ)) * ((star V' * R * V : unitaryGroup I ℂ) : Mat I) := by
      simp only [H, hLR, hz', Complex.ofReal_one, hD, Submonoid.coe_mul, mul_assoc,
        Unitary.coe_star]
    let a (i : I) := ‖H z i i‖
    have ha : ∑ i, a i ^ p ≤ ∑ i, d i ^ p := by
      simpa only [a, hform] using diag_pow_le hp (star U * L * U') (star V' * R * V) d hd
    calc
      ‖f z‖ ≤ ∑ i, ‖weight (s i) ((q * (1 - p⁻¹) : ℝ) : ℂ)‖ * a i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_weight_re, hkre, hz']
        simp only [a, k, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_inv, one_div]
        exact le_rfl
      _ ≤ M ^ (1 - p⁻¹) * (∑ i, a i ^ p) ^ p⁻¹ :=
        sum_weighted_le hp hq₀ s a hs (fun _ => norm_nonneg _)
      _ ≤ M ^ (1 - p⁻¹) * P := by
        have hP := schatten_factor hp₀ U' V' d hd
        rw [← hD, one_div] at hP
        change P = _ at hP
        rw [hP]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hM₀ _)
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) ha
          (inv_nonneg.mpr hp₀.le)
  have hmidH : H (θ : ℂ) = diagonal (fun i => (s i : ℂ)) := by
    rw [show H (θ : ℂ) = star (U : Mat I) * G (θ : ℂ) * (V : Mat I) by rfl, hS]
    let D : Mat I := diagonal fun i => (s i : ℂ)
    calc
      _ = (star (U : Mat I) * (U : Mat I)) * D * (star (V : Mat I) * (V : Mat I)) := by
        simp only [D, mul_assoc]
      _ = _ := by rw [coe_star_mul_self, coe_star_mul_self, one_mul, mul_one]
  have hkθ : k (θ : ℂ) = ((q - 1 : ℝ) : ℂ) := by
    dsimp only [k]
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    dsimp [θ]
    field_simp
  have hmid : ‖f (θ : ℂ)‖ = M := by
    have hqi : 0 < q - 1 := sub_pos.mpr (hp.trans_lt hpq)
    have hi (i : I) : (s i ^ (q - 1) : ℝ) * s i = s i ^ q := by
      calc
        _ = s i ^ (q - 1) * s i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s i ^ q := by
          rw [← Real.rpow_add_of_nonneg (hs i) hqi.le zero_le_one, sub_add_cancel]
    have heq : f (θ : ℂ) = (M : ℂ) := by
      simp only [f, hmidH, diagonal_apply_eq, hkθ, weight_real _ (hs _) _ hqi,
        ← Complex.ofReal_mul, hi, M, Complex.ofReal_sum]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hM₀]
  have hθstrip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
    change (θ : ℂ).re ∈ Icc (0 : ℝ) 1
    simpa using (show θ ∈ Icc (0 : ℝ) 1 from ⟨hθ₀.le, hθ₁.le⟩)
  have hh := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hθstrip hf.diffContOnCl hBdd hleft hright
  rw [hmid, Complex.ofReal_re] at hh
  have hP₀ : 0 ≤ P := by
    obtain ⟨U', V', d, hd, hD⟩ := unitary_svd (G 1)
    change 0 ≤ schattenNorm (ENNReal.ofReal p) (G 1)
    rw [hD, schatten_factor hp₀ U' V' d hd]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hd i) _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hM₀ _) hP₀, ← Real.rpow_mul hM₀, ← mul_assoc,
    ← Real.rpow_add hM] at hh
  have he : 1 - θ + (1 - p⁻¹) * θ = 1 - q⁻¹ := by dsimp [θ]; field_simp; ring
  rw [he, Real.rpow_sub hM, Real.rpow_one] at hh
  have hcancel : M ^ q⁻¹ ≤ P ^ θ := by
    refine le_of_mul_le_mul_left ?_ (div_pos hM (Real.rpow_pos_of_pos hM q⁻¹))
    calc
      _ = M := by field_simp [(Real.rpow_pos_of_pos hM q⁻¹).ne']
      _ ≤ _ := hh
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM₀ _) hcancel hq₀.le
  rw [← Real.rpow_mul hM₀, ← Real.rpow_mul hP₀, inv_mul_cancel₀ hq₀.ne', Real.rpow_one,
    show θ * q = p by exact div_mul_cancel₀ p hq₀.ne'] at hpow
  exact hpow

private lemma family_antitone {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    AntitoneOn (family A B) (Ici 1) := by
  intro p hp q _ hpq
  rcases eq_or_lt_of_le hpq with rfl | hpq
  · exact le_rfl
  exact scaled_schatten_interp hA hB hp hpq

private lemma norm_scaledExp_le {A : Mat I} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖scaledExp t A‖ ≤ Real.exp (t * ‖A‖) := by
  rw [scaledExp_cfc t hA]
  refine norm_cfc_le (Real.exp_nonneg _) fun x hx => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left ((le_abs_self x).trans (spectrum.norm_le_norm_of_mem hx)) ht

/-- The power difference is bounded by telescoping, without a commutation hypothesis. -/
private lemma norm_pow_sub_pow_bound (X Y : Mat I) {c : ℝ} (hc : 1 ≤ c)
    (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c) (n : ℕ) :
    ‖X ^ n - Y ^ n‖ ≤ (n : ℝ) * c ^ n * ‖X - Y‖ := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : X ^ (n + 1) - Y ^ (n + 1) = X ^ n * (X - Y) + (X ^ n - Y ^ n) * Y := by
      simp only [pow_succ, mul_sub, sub_mul]
      abel
    rw [heq]
    calc
      _ ≤ ‖X ^ n * (X - Y)‖ + ‖(X ^ n - Y ^ n) * Y‖ := norm_add_le _ _
      _ ≤ c ^ (n + 1) * ‖X - Y‖ + ((n : ℝ) * c ^ n * ‖X - Y‖) * c := by
        apply add_le_add
        · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          have hp := (norm_pow_le X n).trans (pow_le_pow_left₀ (norm_nonneg X) hX n)
          rw [pow_succ]
          exact hp.trans (le_mul_of_one_le_right (pow_nonneg hc₀ _) hc)
        · exact (norm_mul_le _ _).trans
            (mul_le_mul ih hY (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; rw [pow_succ]; ring

set_option maxHeartbeats 900000 in
/-- The symmetric Lie product formula along the integer powers. -/
private lemma sandwich_limit {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Tendsto (fun n : ℕ => sandwich A B ((2 * (n : ℝ))⁻¹) ^ n) atTop (𝓝 (exp (A + B))) := by
  let S (t : ℝ) := sandwich A B (t / 2)
  let E (t : ℝ) := scaledExp t (A + B)
  let d (t : ℝ) := S t - E t
  let C := ‖A‖ + ‖B‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hscaled (M : Mat I) : HasDerivAt (fun t : ℝ => scaledExp t M) M 0 := by
    simpa only [scaledExp, zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const M (0 : ℝ)
  have hhalf : HasDerivAt (fun t : ℝ => scaledExp (t / 2) A) ((1 / 2 : ℝ) • A) 0 := by
    convert hscaled ((1 / 2 : ℝ) • A) using 1
    funext t
    rw [scaledExp, scaledExp, smul_smul, div_eq_mul_inv, one_div]
  have hS (t : ℝ) : S t = scaledExp (t / 2) A * scaledExp t B * scaledExp (t / 2) A := by
    dsimp only [S, sandwich]
    rw [show 2 * (t / 2) = t by ring]
  have hSderiv : HasDerivAt S (A + B) 0 := by
    change HasDerivAt (fun t => S t) (A + B) 0
    simp_rw [hS]
    have h := (hhalf.mul (hscaled B)).mul hhalf
    simp only [Pi.mul_apply, zero_div, scaledExp, zero_smul, exp_zero, one_mul, mul_one] at h
    have hderiv : (1 / 2 : ℝ) • A + B + (1 / 2 : ℝ) • A = A + B := by
      calc
        _ = ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A) + B := by abel
        _ = A + B := by rw [← add_smul]; norm_num
    rw [hderiv] at h
    exact h
  have hd := (hSderiv.sub (hscaled (A + B))).tendsto_slope_zero
  have hd0 : d 0 = 0 := by simp [d, hS, E, scaledExp]
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (inv_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hδ : Tendsto (fun n : ℕ => (n : ℝ) • d ((n : ℝ)⁻¹)) atTop (𝓝 (0 : Mat I)) := by
    change Tendsto (fun t : ℝ => t⁻¹ • (d (0 + t) - d 0)) _ _ at hd
    simpa only [Function.comp_def, zero_add, hd0, sub_zero, inv_inv, sub_self] using hd.comp hinv
  have hnorm : Tendsto (fun n : ℕ => Real.exp C * ‖(n : ℝ) • d ((n : ℝ)⁻¹)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hδ.norm.const_mul (Real.exp C)
  have hlim : Tendsto (fun n : ℕ => S ((n : ℝ)⁻¹) ^ n) atTop (𝓝 (exp (A + B))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ hnorm
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let t := (n : ℝ)⁻¹
    have ht : 0 ≤ t := (inv_pos.mpr hn₀).le
    have ht₂ : 0 ≤ t / 2 := by positivity
    have hprod : ‖S t‖ ≤ Real.exp (t * C) := by
      rw [hS]
      calc
        _ ≤ (‖scaledExp (t / 2) A‖ * ‖scaledExp t B‖) * ‖scaledExp (t / 2) A‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (Real.exp (t / 2 * ‖A‖) * Real.exp (t * ‖B‖)) * Real.exp (t / 2 * ‖A‖) := by
          have ha := norm_scaledExp_le hA ht₂
          have hb := norm_scaledExp_le hB ht
          gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [C]; ring
    have hsingle : ‖E t‖ ≤ Real.exp (t * C) :=
      (norm_scaledExp_le (hA.add hB) ht).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le A B) ht))
    have hEpow : E t ^ n = exp (A + B) := by
      change exp (t • (A + B)) ^ n = _
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [show (n : ℝ) * t = 1 from mul_inv_cancel₀ hn₀.ne', one_smul]
    rw [← hEpow]
    refine (norm_pow_sub_pow_bound (S t) (E t) (Real.one_le_exp (mul_nonneg ht hC))
      hprod hsingle n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← mul_assoc, show (n : ℝ) * t = 1 from mul_inv_cancel₀ hn₀.ne', one_mul]
    change (n : ℝ) * Real.exp C * ‖d t‖ = Real.exp C * ‖(n : ℝ) • d t‖
    rw [norm_smul, Real.norm_of_nonneg hn₀.le]
    ring
  refine hlim.congr fun n => ?_
  have heq : (n : ℝ)⁻¹ / 2 = (2 * (n : ℝ))⁻¹ := by rw [div_eq_mul_inv, mul_inv, mul_comm]
  change sandwich A B ((n : ℝ)⁻¹ / 2) ^ n = _
  rw [heq]

private lemma family_even_limit {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Tendsto (fun n : ℕ => family A B (2 * (n : ℝ))) atTop (𝓝 (exp (A + B)).trace.re) := by
  let tr := (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
  have htr := Complex.continuous_re.comp tr.continuous
  have h := (htr.tendsto (exp (A + B))).comp (sandwich_limit hA hB)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hpos : 0 < 2 * (n : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr hn)
  change (sandwich A B ((2 * (n : ℝ))⁻¹) ^ n).trace.re = _
  rw [family_eq_trace hA hB hpos, mul_div_cancel_left₀ _ two_ne_zero,
    supportPower_nat (sandwich_psd hA hB _) hn]

private lemma family_limit {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Tendsto (family A B) atTop (𝓝 (exp (A + B)).trace.re) := by
  have hm := family_antitone hA hB
  have hs := family_even_limit hA hB
  have hg : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hlower (p : ℝ) (hp : 1 ≤ p) : (exp (A + B)).trace.re ≤ family A B p := by
    apply le_of_tendsto hs
    filter_upwards [hg.eventually (eventually_ge_atTop p)] with n hn
    exact hm hp (hp.trans hn) hn
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨n, hn⟩ := hs ε hε
  let m := max n 1
  have hm₀ : 1 ≤ 2 * (m : ℝ) := by
    have : 1 ≤ (m : ℝ) := by exact_mod_cast (le_max_right n 1)
    linarith
  refine ⟨2 * (m : ℝ), fun p hp => ?_⟩
  have hb := hm hm₀ (hm₀.trans hp) hp
  have hc := hn m (le_max_left n 1)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlower _ (hm₀.trans hp)))]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlower _ hm₀))] at hc
  exact (sub_le_sub_right hb _).trans_lt hc

private lemma family_two {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    family A B 2 = (exp A * exp B).trace.re := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  rw [family_eq_trace hA hB htwo, div_self (show (2 : ℝ) ≠ 0 by norm_num)]
  rw [← Nat.cast_one (R := ℝ), supportPower_nat (sandwich_psd hA hB _) Nat.one_pos, pow_one]
  rw [sandwich, mul_inv_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num),
    Matrix.trace_mul_comm (scaledExp (2 : ℝ)⁻¹ A * scaledExp 1 B), ← mul_assoc,
    ← scaledExp_add, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num]
  simp only [scaledExp, one_smul]

end GoldenThompsonFamily

open GoldenThompsonFamily

/-- The Schatten power family in Corollary 2.3 and its Golden–Thompson consequence. -/
theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A B : Mat I) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let F : ℝ → ℝ := fun p =>
      (schattenNorm (ENNReal.ofReal p)
        (NormedSpace.exp ((p⁻¹ : ℂ) • B) * NormedSpace.exp ((p⁻¹ : ℂ) • A))) ^ p
    AntitoneOn F (Set.Ici 1) ∧
    (∀ p : ℝ, 1 ≤ p → F p =
      (supportPower (NormedSpace.exp ((p⁻¹ : ℂ) • A) *
        NormedSpace.exp (((2 / p : ℝ) : ℂ) • B) *
        NormedSpace.exp ((p⁻¹ : ℂ) • A)) (p/2)).trace.re) ∧
    Tendsto F atTop (nhds ((NormedSpace.exp (A + B)).trace.re)) ∧
    (NormedSpace.exp (A + B)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp B).trace.re ∧
    (NormedSpace.exp A * NormedSpace.exp B).trace.re =
      schattenNorm 2 (NormedSpace.exp ((1/2 : ℂ) • B) *
        NormedSpace.exp ((1/2 : ℂ) • A)) ^ (2 : ℝ) := by
  have hcast (p : ℝ) : ((p⁻¹ : ℝ) : ℂ) = (p⁻¹ : ℂ) := Complex.ofReal_inv p
  have hF (p : ℝ) : family A B p = schattenNorm (ENNReal.ofReal p)
      (exp ((p⁻¹ : ℂ) • B) * exp ((p⁻¹ : ℂ) • A)) ^ p := by
    simp only [family, scaledExp_complex, hcast]
  dsimp only
  simp_rw [← hF]
  have hm := family_antitone hA hB
  have hl := family_limit hA hB
  have h2 := family_two hA hB
  refine ⟨hm, ?_, hl, ?_, ?_⟩
  · intro p hp
    rw [family_eq_trace hA hB (zero_lt_one.trans_le hp), sandwich, ← div_eq_mul_inv]
    simp only [scaledExp_complex, hcast]
  · rw [← h2]
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    exact hm (by norm_num) (by change 1 ≤ p; linarith) hp
  · rw [← h2, family, scaledExp_complex, scaledExp_complex]
    norm_num [Complex.ofReal_inv]
