-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.erasure_survival_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T01:25:56.776683+00:00
-- url     : https://prove2.me/submissions/20ab0e3e-aa00-4e31-ba9d-d8cb5c6bf673

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67 Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Kronecker InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "op" => (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I))
open scoped ComplexOrder


-- A projection preserves length only on its range.
private lemma proj_norm (P : Matrix I I ℂ) (hp : Pᴴ = P) (hi : P * P = P)
    (x : EuclideanSpace ℂ I) :
    ‖op P x‖ ≤ ‖x‖ ∧ (‖x‖ ≤ ‖op P x‖ → op P x = x) := by
  let A := op P
  have ha : ContinuousLinearMap.adjoint A = A := by
    change star (op P) = _
    rw [← map_star, star_eq_conjTranspose, hp]
  have h2 : A (A x) = A x := by
    change (op P * op P) x = _
    rw [← map_mul, hi]
  have h := ContinuousLinearMap.adjoint_inner_left A x (A x)
  rw [ha, h2, inner_self_eq_norm_sq_to_K] at h
  have hs := norm_sub_sq (𝕜 := ℂ) (A x) x
  rw [h] at hs
  simp [← Complex.ofReal_pow] at hs
  change ‖A x‖ ≤ ‖x‖ ∧ (‖x‖ ≤ ‖A x‖ → A x = x)
  constructor
  · nlinarith [sq_nonneg ‖A x - x‖, norm_nonneg x]
  intro hle
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg x, norm_nonneg (A x - x)]

private lemma iso_norm (R : Matrix I I ℂ) (hr : Rᴴ * R = 1) (x : EuclideanSpace ℂ I) :
    ‖op R x‖ = ‖x‖ := by
  have h := ContinuousLinearMap.adjoint_inner_left (op R) x (op R x)
  change ⟪(star (op R) * op R) x, x⟫_ℂ = _ at h
  rw [← map_star, ← map_mul, star_eq_conjTranspose, hr, map_one,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h.symm)

omit [DecidableEq I] [DecidableEq K] in
private lemma avg_rigid (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (z : K → EuclideanSpace ℂ I) (hz : ∀ k, ‖z k‖ ≤ 1)
    (y : EuclideanSpace ℂ I) (hy : y = ∑ k, p k • z k) (hb : 1 ≤ ‖y‖) :
    ∀ k, 0 < p k → z k = y := by
  have he : ∑ k, p k * ‖z k - y‖ ^ 2 ≤ 0 := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    have ht : ∑ k, p k * ‖z k‖ ^ 2 ≤ 1 := by
      refine le_trans (b := ∑ k, p k) (Finset.sum_le_sum fun i _ => ?_) hs.le
      exact mul_le_of_le_one_right (hp i) (by nlinarith [hz i, norm_nonneg (z i)])
    have hu : ∑ i, p i * 2 * ⟪z i, y⟫_ℝ = 2 * ‖y‖ ^ 2 := by
      conv_rhs => rw [← real_inner_self_eq_norm_sq]
      have hv : ⟪y, y⟫_ℝ = ∑ i, p i * ⟪z i, y⟫_ℝ := by
        conv_lhs => lhs; rw [hy]
        simp [sum_inner, real_inner_smul_left]
      rw [hv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hu]
    nlinarith
  intro k hk
  have ht := Finset.single_le_sum (f := fun i => p i * ‖z i - y‖ ^ 2)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (Finset.mem_univ k)
  by_contra h
  exact (not_lt.mpr (ht.trans he)) (mul_pos hk (pow_pos (norm_sub_pos_iff.mpr h) 2))

omit [DecidableEq K] in
private lemma rigid (P : Matrix I I ℂ) (hp : Pᴴ = P) (hi : P * P = P)
    (R : K → Matrix I I ℂ) (hr : ∀ k, (R k)ᴴ = R k) (hr2 : ∀ k, R k * R k = 1)
    (p : K → ℝ) (hn : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (hb : 1 ≤ ‖∑ k, (p k : ℂ) • (P * R k * P)‖) :
    ∃ x y : EuclideanSpace ℂ I, y ≠ 0 ∧ op P x = x ∧ op P y = y ∧
      ∀ k, 0 < p k → op (R k) x = y ∧ op (R k) y = x := by
  let M := op (∑ k, (p k : ℂ) • (P * R k * P))
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ I) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) M.continuous.norm.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  let y := M x
  have hy : 1 ≤ ‖y‖ := by
    apply le_trans (b := ‖M‖)
    · simpa only [M, l2_opNorm_toEuclideanCLM] using hb
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro z hz
    exact hmax (show z ∈ Metric.closedBall 0 1 by simp [hz])
  let z := fun k => op P (op (R k) (op P x))
  have hu (k : K) := iso_norm (R k) (by rw [hr,hr2]) (op P x)
  have hz (k : K) : ‖z k‖ ≤ ‖op P x‖ :=
    (proj_norm P hp hi _).1.trans_eq (hu k)
  have ht := (proj_norm P hp hi x).1.trans hx
  have hav : y = ∑ k, p k • z k := by
    simp only [y, M, z, map_sum, map_smul, map_mul, _root_.sum_apply,
      mul_apply_eq_comp, _root_.smul_apply]
    simp only [Complex.coe_smul]
  have he := avg_rigid p hn hs z (fun k => (hz k).trans ht) y hav hy
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun k _ => h k)]
  have hlow := hy.trans ((congrArg norm (he j hj)).ge.trans (hz j))
  have hpx := (proj_norm P hp hi x).2 (hx.trans hlow)
  have hfix (k : K) (hk : 0 < p k) : op (R k) x = y := by
    have h := (proj_norm P hp hi (op (R k) (op P x))).2
      ((hu k).le.trans (ht.trans (hy.trans (congrArg norm (he k hk)).ge)))
    exact (congrArg (op (R k)) hpx).symm.trans (h.symm.trans (he k hk))
  refine ⟨x,y, by intro h; norm_num [h] at hy, hpx, ?_, ?_⟩
  · have h : op P (z j) = z j := by
      unfold z
      change (op P * op P) _ = _
      rw [← map_mul, hi]
    rwa [he j hj] at h
  intro k hk
  refine ⟨hfix k hk, ?_⟩
  rw [← hfix k hk]
  change (op (R k) * op (R k)) x = x
  rw [← map_mul, hr2, map_one, one_apply_eq_self]


-- Row vectorization sends conjugation by A to A tensor conjugate A.
private def dbl (A : Matrix I I ℂ) := A ⊗ₖ Aᴴᵀ
omit [DecidableEq I] in
private lemma dbl_mul (A B : Matrix I I ℂ) : dbl (A * B) = dbl A * dbl B := by
  simp only [dbl, conjTranspose_mul, transpose_mul, mul_kronecker_mul]
omit [Fintype I] [DecidableEq I] in
private lemma dbl_h (A : Matrix I I ℂ) (h : Aᴴ = A) : (dbl A)ᴴ = dbl A := by
  simp only [dbl, conjTranspose_kronecker, h]
  exact congrArg (fun B => A ⊗ₖ Bᵀ) h
omit [Fintype I] in
private lemma dbl_one : dbl (1 : Matrix I I ℂ) = 1 := by simp [dbl]

private def unvec (x : EuclideanSpace ℂ (I × I)) : Matrix I I ℂ :=
  Matrix.of fun i j => x (i,j)

private lemma dbl_act (A : Matrix I I ℂ) (x : EuclideanSpace ℂ (I × I)) :
    unvec (toEuclideanCLM (𝕜 := ℂ) (n := I × I) (dbl A) x) = A * unvec x * Aᴴ := by
  have he : x = WithLp.toLp 2 (Matrix.vec (unvec x)ᵀ) := rfl
  conv_lhs => arg 1; rw [he]
  rw [toEuclideanCLM_toLp, dbl, kronecker_mulVec_vec]
  have ht : Aᴴᵀ * (unvec x)ᵀ * Aᵀ = (A * unvec x * Aᴴ)ᵀ := by
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
  rw [ht]
  rfl

omit [DecidableEq I] in
private lemma pure_sq (v : EuclideanSpace ℂ I) (hv : IsState v) :
    pureDensity v * pureDensity v = pureDensity v := by
  have h : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    simp [show ‖v‖ = 1 from hv]
  change vecMulVec v.ofLp (star v.ofLp) * vecMulVec v.ofLp (star v.ofLp) = _
  rw [vecMulVec_mul_vecMulVec, h, one_smul]
  rfl

omit [DecidableEq K] in
private lemma pi_sq (S : K → Matrix I I ℂ) :
    samplePi S * samplePi S = samplePi S := by
  unfold samplePi
  rw [← cfc_mul _ _ _ (by exact Matrix.finite_real_spectrum.continuousOn _) (by exact Matrix.finite_real_spectrum.continuousOn _)]
  congr 1
  funext x
  split <;> simp

-- Extend annihilation from the anchor to all supported matrices by induction on words.
private lemma kill (S : K → Matrix I I ℂ) (hg : Generates S) (a : K)
    (ha : S a ≠ 0) (X Y : Matrix I I ℂ) (hy : samplePi S * Y = Y)
    (hx0 : S a * X = 0) (hy0 : S a * Y = 0)
    (he : ∀ k, k ≠ a → (1 - 2 • S k) * X = Y * (1 - 2 • S k) ∧
      (1 - 2 • S k) * Y = X * (1 - 2 • S k)) : Y = 0 := by
  have hw (w : List K) : S a * (w.map S).prod * X = 0 ∧ S a * (w.map S).prod * Y = 0 := by
    induction w using List.reverseRecOn with
    | nil => simpa using And.intro hx0 hy0
    | append_singleton w k ih =>
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ← Matrix.mul_assoc]
      let B := S a * (w.map S).prod
      have h1 : B * X = 0 := ih.1
      have h2 : B * Y = 0 := ih.2
      by_cases hk : k = a
      · rw [hk, Matrix.mul_assoc, Matrix.mul_assoc _ _ Y, hx0, hy0]
        simp
      obtain ⟨h3,h4⟩ := he k hk
      have h5 := congrArg (B * ·) h3
      have h6 := congrArg (B * ·) h4
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        ← Matrix.mul_assoc, h1, h2, zero_mul, smul_zero, sub_zero, zero_sub,
        neg_eq_zero] at h5 h6
      constructor
      · rw [← Nat.cast_smul_eq_nsmul ℂ] at h5; exact (smul_eq_zero.mp h5).resolve_left (by norm_num)
      · rw [← Nat.cast_smul_eq_nsmul ℂ] at h6; exact (smul_eq_zero.mp h6).resolve_left (by norm_num)
  have hall (Z : Matrix I I ℂ) : S a * Z * Y = 0 := by
    have hmem := (hg (samplePi S * Z * samplePi S)).mpr (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pi_sq, Matrix.mul_assoc _ (samplePi S), pi_sq])
    have aux (W : Matrix I I ℂ) (h : W ∈ sampleAlgebra S) : S a * W * Y = 0 := by
      unfold sampleAlgebra at h
      induction h using Submodule.span_induction with
      | mem z hz => obtain ⟨w,_,rfl⟩ := hz; exact (hw w).2
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
      | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]
    have hs := (hg (S a)).mp (Submodule.subset_span ⟨[a], by simp, by simp⟩)
    have heq : S a * samplePi S = S a := by
      calc
        _ = samplePi S * S a * samplePi S * samplePi S := congrArg (· * samplePi S) hs.symm
        _ = _ := by rw [Matrix.mul_assoc _ (samplePi S), pi_sq, hs]
    have h := aux _ hmem
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, heq, Matrix.mul_assoc _ (samplePi S), hy] at h
  obtain ⟨i,j,hij⟩ : ∃ i j, S a i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  ext u v
  have h := congrArg (fun M => M i v) (hall (Matrix.single j u 1))
  simpa [Matrix.mul_apply, Matrix.single, ite_and, hij] using h

private lemma prob (a : K) (hk : 2 ≤ Fintype.card K) :
    (∀ k, 0 ≤ nonanchorProbability a k) ∧
    (∑ k, nonanchorProbability a k = 1) ∧
    (∀ k, k ≠ a → 0 < nonanchorProbability a k) := by
  have hn : 0 < Fintype.card K - 1 := by omega
  refine ⟨fun k => by unfold nonanchorProbability; split <;> positivity, ?_, ?_⟩
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [nonanchorProbability, if_true, add_zero]
    rw [Finset.sum_congr rfl (g := fun _ => ((↑(Fintype.card K - 1) : ℝ)⁻¹))
      (fun i hi => if_neg (Finset.mem_erase.mp hi).1), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, mul_inv_cancel₀ (by positivity)]
  intro k h
  rw [nonanchorProbability, if_neg h]
  positivity

omit [DecidableEq K] in
private lemma geometry (phi : K → EuclideanSpace ℂ I) (a : K)
    (hv : ∀ k, IsState (phi k)) (hg : Generates (pureSamples phi)) :
    let P := samplePi (pureSamples phi)
    let A := pureDensity (phi a)
    let Q := P - A
    P * A = A ∧ A * P = A ∧ Qᴴ = Q ∧ Q * Q = Q ∧ A * Q = 0 ∧ P * Q = Q := by
  intro P A Q
  have hs : P * A * P = A :=
    (hg A).mp (Submodule.subset_span ⟨[a], by simp, by simp [A,pureSamples]⟩)
  have hi : P * P = P := pi_sq _
  have ha : A * A = A := pure_sq _ (hv a)
  have hl : P * A = A := by
    calc
      _ = P * (P * A * P) := congrArg (P * ·) hs.symm
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, hs]
  have hr : A * P = A := by rwa [hl] at hs
  have hh : Pᴴ = P := IsSelfAdjoint.cfc
  have hh' : Aᴴ = A := (pureDensity_posSemidef _).isHermitian
  refine ⟨hl,hr, ?_, ?_, ?_, ?_⟩ <;> unfold Q <;>
    simp [conjTranspose_sub,hh,hh',mul_sub,sub_mul,hl,hr,hi,ha]

private lemma refl_info (v : EuclideanSpace ℂ I) (hv : IsState v) :
    (sampleReflection v)ᴴ = sampleReflection v ∧ sampleReflection v * sampleReflection v = 1 := by
  have hh : (pureDensity v)ᴴ = pureDensity v := (pureDensity_posSemidef _).isHermitian
  unfold sampleReflection
  constructor
  · simp [hh,two_mul]
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pure_sq v hv]
    abel

-- Equality in the norm bound would give two matrices interchanged by every reflection.
private lemma strict_gap (phi : K → EuclideanSpace ℂ I) (a : K)
    (hk : 2 ≤ Fintype.card K) (hv : ∀ k, IsState (phi k)) (hg : Generates (pureSamples phi)) :
    lambdaPerp phi a < 1 := by
  let P := samplePi (pureSamples phi)
  let A := pureDensity (phi a)
  let Q := P - A
  let R := fun k => sampleReflection (phi k)
  obtain ⟨_,_,hq,hq2,haq,hpq⟩ := geometry phi a hv hg
  have hr (k : K) : (R k)ᴴ = R k := (refl_info _ (hv k)).1
  have hr2 (k : K) : R k * R k = 1 := (refl_info _ (hv k)).2
  obtain ⟨hn,hs,hp⟩ := prob a hk
  by_contra! hb
  change 1 ≤ ‖∑ k, (nonanchorProbability a k : ℂ) • dbl (Q * R k * Q)‖ at hb
  simp only [dbl_mul] at hb
  obtain ⟨x,y,hy,hxq,hyq,he⟩ :=
    rigid (dbl Q) (dbl_h Q hq) (by rw [← dbl_mul,hq2]) (fun k => dbl (R k))
      (fun k => dbl_h _ (hr k)) (fun k => by rw [← dbl_mul,hr2,dbl_one]) _ hn hs hb
  have fixed (z : EuclideanSpace ℂ (I × I))
      (hz : toEuclideanCLM (𝕜 := ℂ) (n := I × I) (dbl Q) z = z) :
      P * unvec z = unvec z ∧ A * unvec z = 0 := by
    have ht := dbl_act Q z
    rw [hz] at ht
    constructor
    · calc
        _ = P * (Q * unvec z * Qᴴ) := congrArg (P * ·) ht
        _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpq]; exact ht.symm
    · calc
        _ = A * (Q * unvec z * Qᴴ) := congrArg (A * ·) ht
        _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, haq, zero_mul, zero_mul]
  have ha : pureSamples phi a ≠ 0 := by
    intro h
    have hv0 : phi a = 0 := by
      ext i
      have h0 := congrArg (fun M => M i i) h
      simpa [pureSamples,pureDensity] using h0
    have := hv a
    simp [IsState,hv0] at this
  have hzero : unvec y = 0 := by
    refine kill _ hg a ha (unvec x) _ (fixed y hyq).1 (fixed x hxq).2 (fixed y hyq).2 ?_
    intro k hka
    obtain ⟨h1,h2⟩ := he k (hp k hka)
    have t1 := dbl_act (R k) x
    have t2 := dbl_act (R k) y
    rw [h1, hr] at t1
    rw [h2, hr] at t2
    change R k * unvec x = unvec y * R k ∧ R k * unvec y = unvec x * R k
    constructor
    · rw [t1, Matrix.mul_assoc _ (R k), hr2, Matrix.mul_one]
    · rw [t2, Matrix.mul_assoc _ (R k), hr2, Matrix.mul_one]
  apply hy
  ext ⟨i,j⟩
  exact congrArg (fun M => M i j) hzero


-- Hilbert-Schmidt estimates for density matrices and support projectors.
private def flatM (X : Matrix I I ℂ) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 (Matrix.vec Xᵀ)

omit [DecidableEq I] in
private lemma flat_inner (X Y : Matrix I I ℂ) :
    ⟪flatM X, flatM Y⟫_ℂ = (Xᴴ * Y).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star (Matrix.vec Xᵀ) ⬝ᵥ Matrix.vec Yᵀ = _
  rw [star_vec_dotProduct_vec, ← trace_transpose (Xᵀᴴ * Yᵀ), transpose_mul,
    transpose_transpose, show Xᵀᴴᵀ = Xᴴ from rfl, trace_mul_comm]

omit [DecidableEq I] in
private lemma flat_sq (X : Matrix I I ℂ) :
    ‖flatM X‖ ^ 2 = (Xᴴ * X).trace.re := by
  rw [← flat_inner, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

omit [DecidableEq I] in
private lemma pure_tr (v : EuclideanSpace ℂ I) (hv : IsState v) :
    (pureDensity v).trace = 1 := by
  change v.ofLp ⬝ᵥ star v.ofLp = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  simp [show ‖v‖ = 1 from hv]

omit [DecidableEq K] in
private lemma pi_tr (S : K → Matrix I I ℂ) :
    (samplePi S).trace = (sampleDimension S : ℂ) := by
  have hlin : (toEuclideanLin : Matrix I I ℂ ≃ₗ[ℂ] _) =
      Matrix.toLin (PiLp.basisFun 2 ℂ I) (PiLp.basisFun 2 ℂ I) := rfl
  have h : IsIdempotentElem (toEuclideanLin (samplePi S)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, hlin, ← Matrix.toLin_mul, pi_sq]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace
  unfold sampleDimension
  rw [← ht, hlin, Matrix.trace_toLin_eq]

private lemma density_flat (X : Matrix I I ℂ) (hx : IsDensityMatrix X) :
    ‖flatM X‖ ≤ 1 := by
  have h := hx.1.isHermitian
  have ht := congrArg Complex.re (h.trace_eq_sum_eigenvalues.symm.trans hx.2)
  simp at ht
  have hsq : ‖flatM X‖ ^ 2 ≤ 1 := by
    rw [flat_sq, show Xᴴ = X from h]
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp
    refine le_trans (b := ∑ i, h.eigenvalues i) (Finset.sum_le_sum fun i _ => ?_) ht.le
    have hp : 0 ≤ h.eigenvalues i := hx.1.eigenvalues_nonneg i
    have hb : h.eigenvalues i ≤ 1 := (Finset.single_le_sum (f := h.eigenvalues)
      (fun j _ => hx.1.eigenvalues_nonneg j) (Finset.mem_univ i)).trans ht.le
    nlinarith
  nlinarith


-- Evaluate the two ancilla rows of the erasure isometry.
private def stackM (B : Bool → Matrix I I ℂ) : Matrix (I × Bool) I ℂ :=
  Matrix.of fun i j => B i.2 i.1 j

private lemma ctr_stack (R : Matrix I I ℂ) (B : Bool → Matrix I I ℂ) :
    systemControlled R * stackM B =
    stackM (fun b => if b then R * B true else B false) := by
  ext ⟨i,b⟩ j
  cases b <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
    systemControlled, controlled, stackM, Matrix.one_apply]

private lemma had_stack (B : Bool → Matrix I I ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ QAlgorithms.hadamard) * stackM B =
    stackM (fun b => (QAlgorithms.hadamard b false) • B false + (QAlgorithms.hadamard b true) • B true) := by
  ext ⟨i,b⟩ j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    stackM, Matrix.one_apply, add_comm]

omit [Fintype K] [DecidableEq K] in
private lemma gate_stack (phi : K → EuclideanSpace ℂ I) (a k : K) :
    erasureGate phi a k * stackM (fun b => minusVector b • (1 : Matrix I I ℂ)) =
      stackM (fun b => if b then sampleReflection (phi k) * (1 - pureDensity (phi a))
                      else pureDensity (phi a)) := by
  rw [erasureGate, Matrix.kronecker, Matrix.mul_assoc, Matrix.mul_assoc, ctr_stack, had_stack, ctr_stack]
  congr 1
  funext b
  let r : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hr : r * r = (2 : ℂ)⁻¹ := by
    unfold r
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold r at hr
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, QAlgorithms.hadamard, Matrix.of_apply,
    Bool.false_and, Bool.true_and, minusVector, WithLp.ofLp_toLp, mul_neg, mul_smul_comm,
    Matrix.mul_one, neg_smul, smul_neg, smul_smul]
  all_goals
    try apply congrArg (sampleReflection (phi k) * ·)
    simp only [neg_mul, hr, sampleReflection, two_smul ℕ]
    module

private lemma stack_input (X : Matrix I I ℂ) :
    X ⊗ₖ pureDensity minusVector =
    let V := stackM (fun b => minusVector b • (1 : Matrix I I ℂ))
    V * X * Vᴴ := by
  dsimp only
  ext ⟨i,b⟩ ⟨j,c⟩
  simp [Matrix.mul_apply, stackM, pureDensity, kroneckerMap_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  ring

omit [DecidableEq I] in
private lemma stack_trace (X : Matrix I I ℂ) (B : Bool → Matrix I I ℂ) :
    traceRight (stackM B * X * (stackM B)ᴴ) =
    B false * X * (B false)ᴴ + B true * X * (B true)ᴴ := by
  ext i j
  simp [traceRight, Matrix.mul_apply, stackM, add_comm]

omit [Fintype K] [DecidableEq K] in
private lemma branch (phi : K → EuclideanSpace ℂ I) (a k : K) (X : Matrix I I ℂ) :
    let A := pureDensity (phi a)
    let B := sampleReflection (phi k) * (1 - A)
    traceRight (densityConjugation (erasureGate phi a k) (X ⊗ₖ pureDensity minusVector)) =
      A * X * Aᴴ + B * X * Bᴴ := by
  intro A B
  rw [densityConjugation, stack_input]
  dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (erasureGate phi a k)ᴴ,
    ← conjTranspose_mul, gate_stack, stack_trace]
  rfl


-- Track trace, support, and the component orthogonal to the anchor.
private lemma one_step (P A R X Z : Matrix I I ℂ)
    (ha : Aᴴ = A) (hi : A * A = A) (hl : P * A = A) (hr : A * P = A)
    (hp : P * P = P) (hc : P * R = R * P)
    (hu : Rᴴ = R) (hu2 : R * R = 1) (hx : P * X * P = X)
    (hz : (P-A) * X * (P-A) = (P-A) * Z * (P-A)) :
    let Q := P-A
    let C := Q * R * Q
    let B := R * (1-A)
    let W := A * X * Aᴴ + B * X * Bᴴ
    W.trace = X.trace ∧ P * W * P = W ∧ Q * W * Q = Q * (C * Z * C) * Q := by
  intro Q C B W
  have hq : Q * Q = Q := by unfold Q; simp [sub_mul,mul_sub,hi,hl,hr,hp]
  have hqa : Q * A = 0 := by unfold Q; rw [sub_mul,hl,hi,sub_self]
  have haq : A * Q = 0 := by unfold Q; rw [mul_sub,hr,hi,sub_self]
  have hpq : P * Q = Q := by unfold Q; rw [mul_sub,hp,hl]
  have hqp : Q * P = Q := by unfold Q; rw [sub_mul,hp,hr]
  have hb : B * P = R * Q := by unfold B Q; rw [Matrix.mul_assoc,sub_mul,one_mul,hr]
  have hb' : P * Bᴴ = Q * R := by
    unfold B Q
    rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,ha,hu,
      ← Matrix.mul_assoc,mul_sub,mul_one,hl]
  have hw : W = A * X * A + R * (Q * X * Q) * R := by
    unfold W
    rw [ha]
    congr 1
    calc
      _ = B * (P * X * P) * Bᴴ := by rw [hx]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb,
        Matrix.mul_assoc _ P, hb']; simp only [Matrix.mul_assoc]
  rw [hw]
  refine ⟨?_,?_,?_⟩
  · rw [trace_add, trace_mul_cycle A, hi, trace_mul_cycle R, hu2, one_mul,
      trace_mul_cycle Q, hq]
    unfold Q
    rw [sub_mul, trace_sub, add_sub_cancel, ← hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hp, trace_mul_cycle, hp]
  · rw [mul_add,add_mul,← Matrix.mul_assoc P _ A,← Matrix.mul_assoc P A,hl,
      Matrix.mul_assoc _ A P,hr,← Matrix.mul_assoc P _ R,← Matrix.mul_assoc P R,hc,
      Matrix.mul_assoc R P,← Matrix.mul_assoc P _ Q,← Matrix.mul_assoc P Q,hpq,
      Matrix.mul_assoc _ R P,← hc,← Matrix.mul_assoc _ P R,
      Matrix.mul_assoc R _ P,Matrix.mul_assoc _ Q P,hqp]
  · rw [mul_add,add_mul,← Matrix.mul_assoc Q _ A,← Matrix.mul_assoc Q A,hqa,zero_mul,
      zero_mul,zero_mul,zero_add,hz]
    have hcl : Q * C = C := by unfold C; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq]
    have hcr : C * Q = C := by unfold C; rw [Matrix.mul_assoc _ Q,hq]
    rw [← Matrix.mul_assoc Q _ C,← Matrix.mul_assoc Q C,hcl,Matrix.mul_assoc _ C Q,hcr]
    unfold C
    simp only [Matrix.mul_assoc]
    rfl

-- Compare the actual channel with the compressed dynamics, including the initial state.
private lemma survival_identity (phi : K → EuclideanSpace ℂ I) (a : K)
    (hk : 2 ≤ Fintype.card K) (hv : ∀ k, IsState (phi k)) (hg : Generates (pureSamples phi))
    (rho : Matrix I I ℂ) (hd : IsDensityMatrix rho) (hin : InSampleSupport (pureSamples phi) rho)
    (T : ℕ) :
    1 - eraseProbability (nonanchorProbability a) (erasureGate phi a) (phi a) T rho =
      ((samplePi (pureSamples phi) - pureDensity (phi a)) *
        ((compressedReflectionChannel phi a)^[T] rho)).trace.re := by
  let P := samplePi (pureSamples phi)
  let A := pureDensity (phi a)
  let Q := P - A
  let E := coherentErasureChannel (nonanchorProbability a) (erasureGate phi a)
  let D := compressedReflectionChannel phi a
  have hp : P * P = P := pi_sq _
  have ha : Aᴴ = A := (pureDensity_posSemidef _).isHermitian
  have hi : A * A = A := pure_sq _ (hv a)
  obtain ⟨hl,hr,_,hq,_,_⟩ := geometry phi a hv hg
  have hc (k : K) : P * sampleReflection (phi k) = sampleReflection (phi k) * P := by
    obtain ⟨h1,h2,_⟩ := geometry phi k hv hg
    unfold sampleReflection P
    rw [mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,mul_smul_comm,smul_mul_assoc,h1,h2]
  have inv : (E^[T] rho).trace = 1 ∧ P * E^[T] rho * P = E^[T] rho ∧
      Q * E^[T] rho * Q = Q * D^[T] rho * Q := by
    induction T with
    | zero => exact ⟨hd.2,hin,rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' D]
      let X := E^[t] rho
      let Z := D^[t] rho
      let W := fun k => traceRight (densityConjugation (erasureGate phi a k)
        (X ⊗ₖ pureDensity minusVector))
      let C := compressedReflection phi a
      have h (k : K) : (W k).trace = 1 ∧ P * W k * P = W k ∧
          Q * W k * Q = Q * (C k * Z * C k) * Q := by
        unfold W
        rw [branch]
        exact ⟨(one_step P A _ X Z ha hi hl hr hp (hc k) (refl_info _ (hv k)).1
          (refl_info _ (hv k)).2 ih.2.1 ih.2.2).1.trans ih.1,
          (one_step P A _ X Z ha hi hl hr hp (hc k) (refl_info _ (hv k)).1
          (refl_info _ (hv k)).2 ih.2.1 ih.2.2).2⟩
      change (∑ k, (nonanchorProbability a k : ℂ) • W k).trace = 1 ∧
        P * (∑ k, (nonanchorProbability a k : ℂ) • W k) * P =
          (∑ k, (nonanchorProbability a k : ℂ) • W k) ∧
        Q * (∑ k, (nonanchorProbability a k : ℂ) • W k) * Q =
          Q * (∑ k, (nonanchorProbability a k : ℂ) • (C k * Z * C k)) * Q
      simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.mul_sum, Matrix.sum_mul,
        mul_smul_comm, smul_mul_assoc, fun k => (h k).1, fun k => (h k).2.1,
        fun k => (h k).2.2, smul_eq_mul, mul_one, ← Complex.ofReal_sum, (prob a hk).2.1, Complex.ofReal_one,
        and_self]
  have htr : (P * E^[T] rho).trace = 1 := by
    have h := congrArg Matrix.trace inv.2.1
    rwa [trace_mul_cycle,hp,inv.1] at h
  have ht := congrArg Matrix.trace inv.2.2
  rw [trace_mul_cycle,trace_mul_cycle Q (D^[T] rho), hq] at ht
  change 1 - (A * E^[T] rho).trace.re = (Q * D^[T] rho).trace.re
  rw [← ht]
  change 1 - (A * E^[T] rho).trace.re = ((P-A) * E^[T] rho).trace.re
  rw [sub_mul,trace_sub,htr,Complex.sub_re,Complex.one_re]

private lemma flat_step (phi : K → EuclideanSpace ℂ I) (a : K)
    (hv : ∀ k, IsState (phi k)) (hg : Generates (pureSamples phi)) (X : Matrix I I ℂ) :
    ‖flatM (compressedReflectionChannel phi a X)‖ ≤ lambdaPerp phi a * ‖flatM X‖ := by
  let C := compressedReflection phi a
  let M := ∑ k, (nonanchorProbability a k : ℂ) • dbl (C k)
  let L := toEuclideanCLM (𝕜 := ℂ) (n := I × I)
  have hc (k : K) : (C k)ᴴ = C k := by
    obtain ⟨_,_,hq,_⟩ := geometry phi a hv hg
    unfold C compressedReflection
    dsimp only
    rw [conjTranspose_mul,conjTranspose_mul,hq,(refl_info _ (hv k)).1,Matrix.mul_assoc]
  have hact (k : K) : L (dbl (C k)) (flatM X) = flatM (C k * X * C k) := by
    have h := dbl_act (C k) (flatM X)
    rw [hc] at h
    ext ⟨i,j⟩
    exact congrArg (fun B => B i j) h
  have he : L M (flatM X) = flatM (compressedReflectionChannel phi a X) := by
    unfold M
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,hact]
    ext ⟨i,j⟩
    simp [flatM, Matrix.vec, compressedReflectionChannel, C, Matrix.sum_apply, -Matrix.transpose_mul]
  rw [← he]
  have hn : ‖L M‖ = lambdaPerp phi a := l2_opNorm_toEuclideanCLM M
  rw [← hn]
  exact ContinuousLinearMap.le_opNorm _ _

theorem solution {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (phi : K → EuclideanSpace ℂ I) (a : K)
    (hK : 2 ≤ Fintype.card K) (hphi : ∀ k, IsState (phi k))
    (hgen : Generates (pureSamples phi)) :
    lambdaPerp phi a < 1 ∧
    ∀ rho, IsDensityMatrix rho → InSampleSupport (pureSamples phi) rho → ∀ T : ℕ,
      1 - eraseProbability (nonanchorProbability a) (erasureGate phi a) (phi a) T rho ≤
        Real.sqrt (sampleDimension (pureSamples phi) - 1 : ℝ) * lambdaPerp phi a ^ T := by
  refine ⟨strict_gap phi a hK hphi hgen, ?_⟩
  intro rho hd hin T
  let Q := samplePi (pureSamples phi) - pureDensity (phi a)
  let D := compressedReflectionChannel phi a
  have hl : 0 ≤ lambdaPerp phi a := by
    unfold lambdaPerp specNorm
    exact norm_nonneg _
  have hpow : ‖flatM (D^[T] rho)‖ ≤ lambdaPerp phi a ^ T := by
    induction T with
    | zero => rw [pow_zero]; exact density_flat _ hd
    | succ t ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      exact (flat_step phi a hphi hgen _).trans (mul_le_mul_of_nonneg_left ih hl)
  obtain ⟨_,_,hh,hq,_⟩ := geometry phi a hphi hgen
  have hn : ‖flatM Q‖ = Real.sqrt (sampleDimension (pureSamples phi) - 1 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (flatM Q)),flat_sq]
    unfold Q
    rw [hh,hq,trace_sub,pi_tr,pure_tr _ (hphi a)]
    simp
  have ht := re_inner_le_norm (𝕜 := ℂ) (flatM Q) (flatM (D^[T] rho))
  rw [flat_inner, show Qᴴ = Q from hh, hn] at ht
  rw [survival_identity phi a hK hphi hgen rho hd hin T]
  exact ht.trans (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _))
