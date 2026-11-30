-- Prove2me | solution 1 for QMatVecLB.CO2.witness_sq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:58:39.48849+00:00
-- url     : https://prove2.me/submissions/47896501-cec9-4edb-bce9-f51d79e35432

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory
noncomputable section
namespace QMatVecLB.CO2.Core
abbrev gvec (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix
noncomputable section
namespace QMatVecLB.CO2.Core
theorem lagL_add (p q : ℝ[X]) : lagL (p + q) = lagL p + lagL q := by
  unfold lagL
  exact sum_add_index p q _ (fun i => by simp) (fun a b c => by ring)
theorem lagL_smul (c : ℝ) (p : ℝ[X]) : lagL (c • p) = c * lagL p := by
  unfold lagL
  rw [sum_smul_index p c _ (fun i => by simp), Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem lagL_neg (p : ℝ[X]) : lagL (-p) = -lagL p := by
  have := lagL_smul (-1) p
  simpa using this
theorem lagL_sub (p q : ℝ[X]) : lagL (p - q) = lagL p - lagL q := by
  rw [sub_eq_add_neg, lagL_add, lagL_neg, sub_eq_add_neg]
theorem lagL_eq_sum (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    lagL p = ∑ m ∈ Finset.range N, (m.factorial : ℝ) * p.coeff m := by
  unfold lagL
  exact sum_over_range' p (fun n => by simp) N hN
theorem lagL_sub_derivative (p : ℝ[X]) : lagL p - lagL (derivative p) = p.coeff 0 := by
  set N := p.natDegree + 1
  have h1 := lagL_eq_sum p (N + 1) (by omega)
  have h2 := lagL_eq_sum (derivative p) N (by
    have := natDegree_derivative_le p; omega)
  rw [h1, h2, Finset.sum_range_succ']
  simp only [coeff_derivative, Nat.factorial_zero, Nat.cast_one, one_mul]
  have : ∀ m ∈ Finset.range N, ((m + 1).factorial : ℝ) * p.coeff (m + 1) -
      (m.factorial : ℝ) * (p.coeff (m + 1) * ((m : ℝ) + 1)) = 0 := by
    intro m _; rw [Nat.factorial_succ]; push_cast; ring
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_eq_zero this, zero_add]
theorem cA_det_add_vecMulVec_field {K : Type*} [Field K] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) K) (h : M.det ≠ 0) (u v : Fin d → K) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  have e : (1 + Matrix.replicateRow Unit v * M⁻¹ * Matrix.replicateCol Unit u).det =
      1 + v ⬝ᵥ (M⁻¹ *ᵥ u) := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_assoc]
  rw [Matrix.vecMulVec_eq (ι := Unit),
    Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h), e,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
theorem cA_map_lhs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    f (M + Matrix.vecMulVec u v).det = (f.mapMatrix M + Matrix.vecMulVec (f ∘ u) (f ∘ v)).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp [Matrix.vecMulVec_apply]
theorem cA_map_rhs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    f (M.det + v ⬝ᵥ (M.adjugate *ᵥ u)) =
      (f.mapMatrix M).det + (f ∘ v) ⬝ᵥ ((f.mapMatrix M).adjugate *ᵥ (f ∘ u)) := by
  rw [map_add, RingHom.map_det, RingHom.map_dotProduct, ← RingHom.map_adjugate]
  congr 2; ext i; simp only [Function.comp_apply, RingHom.map_mulVec]; rfl
theorem cA_det_add_vecMulVec_ne {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (h : M.det ≠ 0) (u v : Fin d → R) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  apply hf
  have hM : (f.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]; exact (map_ne_zero_iff f hf).mpr h
  rw [cA_map_lhs, cA_map_rhs]
  exact cA_det_add_vecMulVec_field (f.mapMatrix M) hM (f ∘ u) (f ∘ v)
theorem det_add_vecMulVec {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let M' : Matrix (Fin d) (Fin d) R[X] := Matrix.charmatrix (-M)
  have hM' : M'.det ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
  have key := cA_det_add_vecMulVec_ne M' hM' (fun i => C (u i)) (fun i => C (v i))
  let ev : R[X] →+* R := Polynomial.evalRingHom 0
  have hmap : ev.mapMatrix M' = M := by
    ext i j
    simp [M', ev, Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have := congrArg ev key
  rw [cA_map_lhs, cA_map_rhs, hmap] at this
  have hu : (ev ∘ fun i => C (u i)) = u := by funext i; simp [ev]
  have hv : (ev ∘ fun i => C (v i)) = v := by funext i; simp [ev]
  rw [hu, hv] at this
  exact this
theorem cA_jacobi_term {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d))
    (i : Fin d) :
    ∏ j, (Matrix.charmatrix S).updateRow i (Pi.single i 1) (σ j) j =
      (∏ j ∈ Finset.univ.erase i, Matrix.charmatrix S (σ j) j) *
        derivative (Matrix.charmatrix S (σ i) i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  by_cases hσ : σ i = i
  · have h1 : derivative (Matrix.charmatrix S (σ i) i) = 1 := by
      rw [hσ, Matrix.charmatrix_apply_eq]; simp
    rw [h1, mul_one, hσ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : σ j ≠ i := by
      intro h; apply (Finset.mem_erase.mp hj).1; exact σ.injective (h.trans hσ.symm)
    rw [Matrix.updateRow_ne hj']
  · have h1 : derivative (Matrix.charmatrix S (σ i) i) = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hσ]; simp
    rw [h1, mul_zero]
    have hj0 : σ.symm i ∈ Finset.univ.erase i := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; apply hσ; conv_lhs => rw [← h]; simp
    rw [Finset.prod_eq_zero hj0, mul_zero]
    rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne]
    exact (Finset.mem_erase.mp hj0).1
theorem trace_adjugate_charmatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.charmatrix S).adjugate.trace = derivative S.charpoly := by
  rw [Matrix.charpoly, Matrix.det_apply, derivative_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.adjugate_apply, Matrix.det_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, derivative_prod_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Units.smul_def, cA_jacobi_term]
theorem cA_memLp_coord {d : ℕ} (j : Fin d) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (fun a : Fin d → ℝ => a j) p (gvec d) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : Fin d => gaussianReal 0 1) j)
  exact h
theorem cA_integrable_coord_mul {d : ℕ} (j k : Fin d) :
    Integrable (fun a : Fin d → ℝ => a j * a k) (gvec d) :=
  (cA_memLp_coord j 2 (by simp)).integrable_mul (cA_memLp_coord k 2 (by simp))
theorem cA_integral_sq_gaussian : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h
theorem cA_integral_coord_mul {d : ℕ} (j k : Fin d) :
    ∫ a, a j * a k ∂(gvec d) = if j = k then 1 else 0 := by
  have hprod : (fun a : Fin d → ℝ => a j * a k) = fun a =>
      ∏ i, ((if i = j then a i else 1) * (if i = k then a i else 1)) := by
    funext a; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
  rw [hprod]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun i (x : ℝ) => (if i = j then x else 1) * (if i = k then x else 1))
    (μ := fun _ : Fin d => gaussianReal 0 1)
  rw [this]
  split_ifs with hjk
  · subst hjk
    rw [Finset.prod_eq_single j]
    · simp only [if_true]; rw [← cA_integral_sq_gaussian]; congr 1; funext x; ring
    · intro i _ hi; simp [hi]
    · simp
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hjk, integral_id_gaussianReal]
theorem cA_charmatrix_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) :
    Matrix.charmatrix (S + Matrix.vecMulVec a a) =
      Matrix.charmatrix S + Matrix.vecMulVec (fun i => -C (a i)) (fun i => C (a i)) := by
  ext i j
  simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, map_add,
    map_mul]
  ring
theorem cA_charpoly_coeff_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ)
    (m : ℕ) :
    (S + Matrix.vecMulVec a a).charpoly.coeff m = S.charpoly.coeff m -
      ∑ j, ∑ k, a j * a k * ((Matrix.charmatrix S).adjugate j k).coeff m := by
  rw [Matrix.charpoly, cA_charmatrix_rankOne, det_add_vecMulVec, ← Matrix.charpoly]
  simp only [dotProduct, Matrix.mulVec, coeff_add, finset_sum_coeff, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show C (a j) * ((Matrix.charmatrix S).adjugate j k * -C (a k)) =
      C (-(a j * a k)) * (Matrix.charmatrix S).adjugate j k by simp only [map_neg, map_mul]; ring,
    coeff_C_mul]
  ring
theorem integrable_charpoly_coeff_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    Integrable (fun a : Fin d → ℝ => (S + Matrix.vecMulVec a a).charpoly.coeff m) (gvec d) := by
  simp_rw [cA_charpoly_coeff_rankOne]
  refine (integrable_const _).sub (integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => (cA_integrable_coord_mul j k).mul_const _)
theorem integral_charpoly_coeff_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    ∫ a, (S + Matrix.vecMulVec a a).charpoly.coeff m ∂(gvec d) =
      (S.charpoly - derivative S.charpoly).coeff m := by
  simp_rw [cA_charpoly_coeff_rankOne]
  rw [integral_sub (integrable_const _) (integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => (cA_integrable_coord_mul j k).mul_const _),
    integral_const, integral_finset_sum _ (fun j _ =>
    integrable_finset_sum _ fun k _ => (cA_integrable_coord_mul j k).mul_const _)]
  simp_rw [integral_finset_sum _ (fun k _ => (cA_integrable_coord_mul _ k).mul_const _),
    integral_mul_const, cA_integral_coord_mul]
  rw [coeff_sub, ← trace_adjugate_charmatrix]
  simp [Matrix.trace, finset_sum_coeff]
theorem integral_lagL_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun a : Fin d → ℝ => lagL (S + Matrix.vecMulVec a a).charpoly) (gvec d) ∧
    ∫ a, lagL (S + Matrix.vecMulVec a a).charpoly ∂(gvec d) = S.charpoly.coeff 0 := by
  have hdeg : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.charpoly.natDegree < d + 1 := by
    intro M; rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  have hL : ∀ a : Fin d → ℝ, lagL (S + Matrix.vecMulVec a a).charpoly =
      ∑ m ∈ Finset.range (d + 1), (m.factorial : ℝ) *
        (S + Matrix.vecMulVec a a).charpoly.coeff m := fun a => lagL_eq_sum _ _ (hdeg _)
  simp_rw [hL]
  refine ⟨integrable_finset_sum _ fun m _ =>
    (integrable_charpoly_coeff_rankOne S m).const_mul _, ?_⟩
  rw [integral_finset_sum _ fun m _ => (integrable_charpoly_coeff_rankOne S m).const_mul _]
  simp_rw [integral_const_mul, integral_charpoly_coeff_rankOne]
  rw [← lagL_eq_sum, lagL_sub, lagL_sub_derivative]
  have h1 := hdeg S
  have h2 := natDegree_derivative_le S.charpoly
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
theorem witness_mul_left {n : ℕ} (H A : RMat n) (hH : Hᵀ * H = 1) :
    witness (H * A) = witness A := by
  unfold witness
  rw [Matrix.transpose_mul, show Aᵀ * Hᵀ * (H * A) = Aᵀ * (Hᵀ * H) * A by
    simp only [Matrix.mul_assoc], hH, Matrix.mul_one]
theorem witness_transpose {n : ℕ} (A : RMat n) : witness Aᵀ = witness A := by
  unfold witness
  rw [Matrix.transpose_transpose, Matrix.charpoly_mul_comm]
theorem cA_gram_updateRow {n : ℕ} (A : RMat n) (i : Fin n) (a : Fin n → ℝ) :
    (Matrix.updateRow A i a)ᵀ * Matrix.updateRow A i a =
      (Matrix.updateRow A i 0)ᵀ * Matrix.updateRow A i 0 + Matrix.vecMulVec a a := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.updateRow_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [if_true, Pi.zero_apply, mul_zero, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun l hl => ?_)
  simp only [if_neg (Finset.ne_of_mem_erase hl)]
theorem integral_witness_updateRow {n : ℕ} (A : RMat n) (i : Fin n) :
    Integrable (fun a => witness (Matrix.updateRow A i a)) (gvec n) ∧
    ∫ a, witness (Matrix.updateRow A i a) ∂gvec n = 0 := by
  set S := (Matrix.updateRow A i 0)ᵀ * Matrix.updateRow A i 0
  have hw : ∀ a, witness (Matrix.updateRow A i a) =
      (-1 : ℝ) ^ n * lagL (S + Matrix.vecMulVec a a).charpoly := by
    intro a; unfold witness; rw [cA_gram_updateRow]
  simp_rw [hw]
  obtain ⟨hint, hval⟩ := integral_lagL_rankOne S
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval]
  have hdet : S.det = 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_eq_zero_of_row_eq_zero (A := Matrix.updateRow A i 0) i (fun j => by simp),
      mul_zero]
  have h := Matrix.det_eq_sign_charpoly_coeff S
  rw [hdet] at h
  have h2 : S.charpoly.coeff 0 = 0 := by
    rcases mul_eq_zero.mp h.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (by norm_num))
    · exact h3
  rw [h2, mul_zero]
theorem cA_memLp_entry {n : ℕ} (i j : Fin n) (q : ENNReal) (hq : q ≠ ⊤) :
    MemLp (fun A : RMat n => A i j) q (gaussMat n) := by
  have hmp : MeasurePreserving (fun A : RMat n => A i j) (gaussMat n) (gaussianReal 0 1) :=
    (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) j).comp
      (measurePreserving_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) i)
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).comp_measurePreserving hmp
theorem cA_memLp_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : ∀ q : ENNReal, q ≠ ⊤ → MemLp f q μ) (hg : ∀ q : ENNReal, q ≠ ⊤ → MemLp g q μ) :
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fun x => f x * g x) q μ := by
  intro q hq
  have h2 : (2 : ENNReal) * q ≠ ⊤ := ENNReal.mul_ne_top (by simp) hq
  have : ENNReal.HolderTriple (2 * q) (2 * q) q := ⟨by
    rw [ENNReal.mul_inv (Or.inr hq) (Or.inl (by simp)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact (hg (2 * q) h2).mul' (hf (2 * q) h2)
theorem cA_memLp_prod {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ q : ENNReal, q ≠ ⊤ → MemLp (f i) q μ) :
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fun x => ∏ i ∈ s, f i x) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro q _; simpa using memLp_const (1 : ℝ)
  | insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact cA_memLp_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
theorem cA_memLp_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : ∀ q : ENNReal, q ≠ ⊤ → MemLp f q μ) (k : ℕ) :
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fun x => f x ^ k) q μ := by
  induction k with
  | zero => intro q _; simpa using memLp_const (1 : ℝ)
  | succ k ih =>
    simp only [pow_succ]
    exact cA_memLp_mul ih hf
theorem memLp_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n × Fin n) ℝ) (p : ENNReal)
    (hp : p ≠ ⊤) :
    MemLp (fun A : RMat n => MvPolynomial.eval (fun ij => A ij.1 ij.2) P) p (gaussMat n) := by
  simp_rw [MvPolynomial.eval_eq']
  refine memLp_finsetSum _ (fun s _ => ?_)
  refine MemLp.const_mul ?_ _
  exact cA_memLp_prod _ _ (fun ij _ => cA_memLp_pow (fun q hq => cA_memLp_entry ij.1 ij.2 q hq) _)
    p hp
theorem cA_witness_eq_eval (n : ℕ) : ∃ Q : MvPolynomial (Fin n × Fin n) ℝ,
    ∀ A : RMat n, witness A = MvPolynomial.eval (fun ij => A ij.1 ij.2) Q := by
  set X := Matrix.mvPolynomialX (Fin n) (Fin n) ℝ
  refine ⟨MvPolynomial.C ((-1 : ℝ) ^ n) * ∑ m ∈ Finset.range (n + 1),
    MvPolynomial.C (m.factorial : ℝ) * (Xᵀ * X).charpoly.coeff m, fun A => ?_⟩
  set ev := MvPolynomial.eval (fun ij : Fin n × Fin n => A ij.1 ij.2)
  have hmap : (Xᵀ * X).map ev = Aᵀ * A := by
    ext i j
    simp [ev, X, Matrix.map_apply, Matrix.mul_apply, Matrix.mvPolynomialX_apply]
  have hdeg : (Aᵀ * A).charpoly.natDegree < n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  unfold witness
  rw [lagL_eq_sum _ (n + 1) hdeg, ← hmap, Matrix.charpoly_map]
  simp only [coeff_map, map_mul, map_sum, ev, MvPolynomial.eval_C]
theorem continuous_witness (n : ℕ) : Continuous (fun A : RMat n => witness A) := by
  obtain ⟨Q, hQ⟩ := cA_witness_eq_eval n
  simp_rw [hQ]
  exact (MvPolynomial.continuous_eval Q).comp
    (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))
theorem memLp_witness (n : ℕ) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (fun A : RMat n => witness A) p (gaussMat n) := by
  obtain ⟨Q, hQ⟩ := cA_witness_eq_eval n
  simp_rw [hQ]
  exact memLp_mvPolynomial Q p hp
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
noncomputable section
namespace QMatVecLB.CO2.Core
theorem cb_orth_norm_sq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) (v : Fin d → ℝ) :
    (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hH,
    Matrix.one_mulVec, dotProduct_comm]
def cbOrthLIE {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toLinearEquiv := LinearEquiv.ofLinear (Matrix.toEuclideanLin H) (Matrix.toEuclideanLin Hᵀ)
      (by
        have hH' : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
        ext v i; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, hH'])
      (by ext v i; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, hH])
    norm_map' := by
      intro v
      have h := cb_orth_norm_sq H hH (WithLp.ofLp v)
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simpa [Matrix.toEuclideanLin_apply, dotProduct, sq] using h }
theorem gvec_map_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    (gvec d).map (fun a => H *ᵥ a) = gvec d := by
  have h0 : (gvec d).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have key : (fun a => H *ᵥ a) =
      (WithLp.ofLp ∘ (cbOrthLIE H hH) ∘ (WithLp.toLp 2) : (Fin d → ℝ) → (Fin d → ℝ)) := by
    ext a i; simp [cbOrthLIE, Matrix.toEuclideanLin_apply]
  have hm1 : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  have hm2 : Measurable (cbOrthLIE H hH) := (cbOrthLIE H hH).continuous.measurable
  have hm3 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) := by fun_prop
  calc (gvec d).map (fun a => H *ᵥ a)
      = (((gvec d).map (WithLp.toLp 2)).map (cbOrthLIE H hH)).map WithLp.ofLp := by
        rw [Measure.map_map hm2 hm1, Measure.map_map hm3 (hm2.comp hm1), key]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
        rw [h0, stdGaussian_map]
    _ = gvec d := by
        rw [← h0, Measure.map_map hm3 hm1]
        have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := by
          ext; rfl
        rw [this, Measure.map_id]
abbrev cbGpair (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1)
abbrev cbGmat (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))
theorem cbGmat_eq_map_curry (n : ℕ) :
    cbGmat n = (cbGpair n).map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin n) => gaussianReal (0 : ℝ) 1)
  simp only [Measure.infinitePi_eq_pi] at h
  rw [h]
theorem cbGmat_map_transpose (n : ℕ) :
    (cbGmat n).map (fun A : Fin n → Fin n → ℝ => fun i j => A j i) = cbGmat n := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin n))
  have hswap : ∀ x : Fin n × Fin n → ℝ, e x = fun p => x p.swap := by
    intro x; ext ⟨i, j⟩
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n × Fin n => ℝ)
      (Equiv.prodComm (Fin n) (Fin n)) x (j, i)
    simpa [e] using this
  have hpres : (cbGpair n).map e = cbGpair n :=
    (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => gaussianReal 0 1)
      (Equiv.prodComm (Fin n) (Fin n))).map_eq
  have hc : Measurable (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) :=
    (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable
  have ht' : Measurable (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by fun_prop
  rw [cbGmat_eq_map_curry, Measure.map_map ht' hc]
  conv_rhs => rw [← hpres, Measure.map_map hc e.measurable]
  congr 1
theorem gaussMat_map_transpose (n : ℕ) :
    (gaussMat n).map (fun A : RMat n => Aᵀ) = gaussMat n :=
  cbGmat_map_transpose n
theorem cbGmat_eq_pi_gvec (n : ℕ) : cbGmat n = Measure.pi (fun _ : Fin n => gvec n) := rfl
theorem cbGmat_map_rowsMulVec {n : ℕ} (H : RMat n) (hH : Hᵀ * H = 1) :
    (cbGmat n).map (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) = cbGmat n := by
  have : ∀ _ : Fin n, SigmaFinite ((gvec n).map (fun a => H *ᵥ a)) := by
    intro _; rw [gvec_map_mulVec H hH]; infer_instance
  rw [cbGmat_eq_pi_gvec, Measure.pi_map_pi (fun _ => by fun_prop)]
  simp_rw [gvec_map_mulVec H hH]
theorem gaussMat_map_mul_left {n : ℕ} (H : RMat n) (hH : Hᵀ * H = 1) :
    (gaussMat n).map (fun A : RMat n => H * A) = gaussMat n := by
  change @Measure.map (Fin n → Fin n → ℝ) (Fin n → Fin n → ℝ) _ _
    (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j) (cbGmat n) = cbGmat n
  have hT : Measurable (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by fun_prop
  have hR : Measurable (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) := by
    apply measurable_pi_lambda; intro j
    exact (Continuous.measurable (by fun_prop : Continuous (fun a : Fin n → ℝ => H *ᵥ a))).comp
      (measurable_pi_apply j)
  have hfac : (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j) =
      (fun A : Fin n → Fin n → ℝ => fun i j => A j i) ∘
        (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) ∘
          (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by
    ext A i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hfac, ← Measure.map_map hT (hR.comp hT), ← Measure.map_map hR hT, cbGmat_map_transpose,
    cbGmat_map_rowsMulVec H hH, cbGmat_map_transpose]
theorem integral_gaussMat_row {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin (m + 1)) (F : RMat (m + 1) → E)
    (hF : Integrable F (gaussMat (m + 1))) :
    ∫ A, F A ∂gaussMat (m + 1) =
      ∫ A, (∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1)) ∂gaussMat (m + 1) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin (m + 1) → ℝ) i
  have hmp : MeasurePreserving e (cbGmat (m + 1))
      ((gvec (m + 1)).prod (Measure.pi fun _ : Fin m => gvec (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gvec (m + 1)) i
  have hsymm := hmp.symm
  have hes : ∀ (a : Fin (m + 1) → ℝ) (R : Fin m → Fin (m + 1) → ℝ),
      e.symm (a, R) = Fin.insertNth i a R := fun a R => rfl
  have hupd : ∀ (b a : Fin (m + 1) → ℝ) (R : Fin m → Fin (m + 1) → ℝ),
      Matrix.updateRow ((e.symm (b, R) : Fin (m + 1) → Fin (m + 1) → ℝ) : RMat (m + 1)) i a =
        (e.symm (a, R) : Fin (m + 1) → Fin (m + 1) → ℝ) := by
    intro b a R
    rw [hes, hes]
    exact Fin.update_insertNth (α := fun _ => Fin (m + 1) → ℝ) i b a R
  change ∫ A, F A ∂(cbGmat (m + 1)) = ∫ A, (∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1)) ∂(cbGmat (m + 1))
  rw [← hsymm.integral_comp' (g := F),
    ← hsymm.integral_comp' (g := fun A => ∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1))]
  have hint : Integrable (fun p => F (e.symm p))
      ((gvec (m + 1)).prod (Measure.pi fun _ : Fin m => gvec (m + 1))) := by
    have := (hsymm.integrable_comp_emb e.symm.measurableEmbedding (g := F)).mpr hF
    exact this
  rw [integral_prod_symm _ hint]
  simp_rw [hupd]
  rw [integral_fun_snd (fun R => ∫ a, F (e.symm (a, R)) ∂gvec (m + 1))]
  simp
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.SQ
open QMatVecLB.CO2.Core
lemma deriv_poly_exp (P P' : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (P' t) t) :
    deriv (fun t => P t * Real.exp (t ^ 2 / 2)) =
      fun t => (P' t + t * P t) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t => P t * Real.exp (t ^ 2 / 2))
      (P' t * Real.exp (t ^ 2 / 2) + P t * (Real.exp (t ^ 2 / 2) * t)) t := (hP t).mul h1.exp
  rw [h2.deriv]; ring
lemma mgf_std : mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t => 1 * Real.exp (t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]; funext t; simp
lemma gmom (k : ℕ) : ∫ x, x ^ k ∂gaussianReal 0 1 =
    iteratedDeriv k (fun t => 1 * Real.exp (t ^ 2 / 2)) 0 := by
  rw [← mgf_std, iteratedDeriv_mgf_zero (by simp)]
  rfl
lemma gm_derivs :
    iteratedDeriv 1 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) = (fun t => t * Real.exp (t ^ 2 / 2)) ∧
    iteratedDeriv 2 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      (fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) ∧
    iteratedDeriv 3 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      (fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) ∧
    iteratedDeriv 4 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      (fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2)) := by
  have e1 : deriv (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
    rw [deriv_poly_exp (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)]
    funext t; ring
  have e2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_poly_exp (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)]
    funext t; ring
  have e3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_poly_exp (fun t => 1 + t ^ 2) (fun t => 2 * t) (fun t =>
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num))]
    funext t; ring
  have e4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_poly_exp (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2) (fun t =>
      (((hasDerivAt_id t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv (by norm_num))]
    funext t; ring
  have i1 : iteratedDeriv 1 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by rw [iteratedDeriv_one, e1]
  have i2 : iteratedDeriv 2 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by rw [iteratedDeriv_succ, i1, e2]
  have i3 : iteratedDeriv 3 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by rw [iteratedDeriv_succ, i2, e3]
  have i4 : iteratedDeriv 4 (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by rw [iteratedDeriv_succ, i3, e4]
  exact ⟨i1, i2, i3, i4⟩
def gm (k : ℕ) : ℝ := ∫ x, x ^ k ∂gaussianReal 0 1
lemma gm0 : gm 0 = 1 := by simp [gm]
lemma gm1 : gm 1 = 0 := by rw [gm, gmom, gm_derivs.1]; simp
lemma gm2 : gm 2 = 1 := by rw [gm, gmom, gm_derivs.2.1]; simp
lemma gm3 : gm 3 = 0 := by rw [gm, gmom, gm_derivs.2.2.1]; simp
lemma gm4 : gm 4 = 3 := by rw [gm, gmom, gm_derivs.2.2.2]; simp
lemma integrable_gpow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) k
lemma gvec_prod {d : ℕ} (e : Fin d → ℕ) : ∫ a, ∏ c, a c ^ e c ∂gvec d = ∏ c, gm (e c) :=
  integral_fintype_prod_eq_prod (fun c (x : ℝ) => x ^ e c)
lemma gvec_prod_int {d : ℕ} (e : Fin d → ℕ) : Integrable (fun a : Fin d → ℝ => ∏ c, a c ^ e c) (gvec d) :=
  Integrable.fintype_prod (f := fun c (x : ℝ) => x ^ e c) (fun _ => integrable_gpow _)
lemma prod_two {d : ℕ} (a : Fin d → ℝ) (j k : Fin d) :
    a j * a k = ∏ c, a c ^ ((if j = c then 1 else 0) + (if k = c then 1 else 0)) := by
  simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq,
    Finset.mem_univ, if_true]
lemma prod_four {d : ℕ} (a : Fin d → ℝ) (j k l m : Fin d) :
    a j * a k * a l * a m = ∏ c, a c ^ ((if j = c then 1 else 0) + (if k = c then 1 else 0) +
      (if l = c then 1 else 0) + (if m = c then 1 else 0)) := by
  simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq,
    Finset.mem_univ, if_true]
lemma int2 {d : ℕ} (j k : Fin d) : Integrable (fun a : Fin d → ℝ => a j * a k) (gvec d) := by
  simp_rw [prod_two _ j k]; exact gvec_prod_int _
lemma int4 {d : ℕ} (j k l m : Fin d) :
    Integrable (fun a : Fin d → ℝ => a j * a k * a l * a m) (gvec d) := by
  simp_rw [prod_four _ j k l m]; exact gvec_prod_int _
lemma mom2 {d : ℕ} (j k : Fin d) :
    ∫ a, a j * a k ∂gvec d = if j = k then 1 else 0 := by
  simp_rw [prod_two _ j k]; rw [gvec_prod]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.prod_eq_single j (fun c _ hc => by simp [Ne.symm hc, gm0]) (by simp)]
    simp [gm2]
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjk, Ne.symm hjk, gm1])]; simp [hjk]
lemma mom4 {d : ℕ} (j k l m : Fin d) :
    ∫ a, a j * a k * a l * a m ∂gvec d =
      (if j = k ∧ l = m then 1 else 0) + (if j = l ∧ k = m then 1 else 0) +
        (if j = m ∧ k = l then 1 else 0) := by
  simp_rw [prod_four _ j k l m]; rw [gvec_prod]
  rcases eq_or_ne j k with rfl | hjk
  · rcases eq_or_ne l m with rfl | hlm
    · rcases eq_or_ne j l with rfl | hjl
      · rw [Finset.prod_eq_single j (fun c _ hc => by simp [Ne.symm hc, gm0]) (by simp)]
        simp [gm4]; norm_num
      · rw [Finset.prod_eq_mul j l hjl (fun c _ hc => by simp [Ne.symm hc.1, Ne.symm hc.2, gm0])
          (by simp) (by simp)]
        simp [hjl, Ne.symm hjl, gm2]
    · rcases eq_or_ne j l with rfl | hjl
      · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hlm, Ne.symm hlm, gm3])]; simp [hlm]
      · rcases eq_or_ne j m with rfl | hjm
        · rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hjl, Ne.symm hjl, gm1])]
          simp [hjl, Ne.symm hjl]
        · rw [Finset.prod_eq_zero (Finset.mem_univ l)
            (by simp [hjl, Ne.symm hjl, hlm, gm1, Ne.symm hlm])]
          simp [hjl, Ne.symm hjl, hlm, hjm]
  · rcases eq_or_ne j l with rfl | hjl
    · rcases eq_or_ne k m with rfl | hkm
      · rw [Finset.prod_eq_mul j k hjk (fun c _ hc => by simp [Ne.symm hc.1, Ne.symm hc.2, gm0])
          (by simp) (by simp)]
        simp [hjk, Ne.symm hjk, gm2]
      · rw [Finset.prod_eq_zero (Finset.mem_univ k)
          (by simp [hjk, Ne.symm hjk, hkm, gm1, Ne.symm hkm])]
        simp [hjk, hkm, Ne.symm hjk]
    · rcases eq_or_ne j m with rfl | hjm
      · rcases eq_or_ne k l with rfl | hkl
        · rw [Finset.prod_eq_mul j k hjk (fun c _ hc => by simp [Ne.symm hc.1, Ne.symm hc.2, gm0])
            (by simp) (by simp)]
          simp [hjk, Ne.symm hjk, gm2]
        · rw [Finset.prod_eq_zero (Finset.mem_univ k)
            (by simp [hjk, Ne.symm hjk, hkl, gm1, Ne.symm hkl])]
          simp [hjk, hkl, hjl]
      · rw [Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp [hjk, hjl, hjm, gm1, Ne.symm hjk, Ne.symm hjl, Ne.symm hjm])]
        simp [hjk, hjl, hjm]
lemma rowInt {d : ℕ} (j k l m : Fin d) :
    ∫ a, (a l * a m - if l = m then 1 else 0) * (a j * a k) ∂gvec d =
      (if j = l ∧ k = m then 1 else 0) + (if j = m ∧ k = l then 1 else 0) := by
  have h : (fun a : Fin d → ℝ => (a l * a m - if l = m then 1 else 0) * (a j * a k)) =
      fun a => a j * a k * a l * a m - (if l = m then 1 else 0) * (a j * a k) := by
    funext a; ring
  rw [h, integral_sub (int4 j k l m) ((int2 j k).const_mul _), integral_const_mul, mom4, mom2]
  by_cases hlm : l = m <;> by_cases hjk : j = k <;> simp [hlm, hjk] <;> split_ifs <;> simp_all
lemma rowInt_int {d : ℕ} (j k l m : Fin d) :
    Integrable (fun a : Fin d → ℝ => (a l * a m - if l = m then 1 else 0) * (a j * a k)) (gvec d) := by
  have h : (fun a : Fin d → ℝ => (a l * a m - if l = m then 1 else 0) * (a j * a k)) =
      fun a => a j * a k * a l * a m - (if l = m then 1 else 0) * (a j * a k) := by
    funext a; ring
  rw [h]; exact (int4 j k l m).sub ((int2 j k).const_mul _)
section Alg
variable {n : ℕ}
def polyS (n : ℕ) : Subalgebra ℝ (RMat n → ℝ) :=
  (MvPolynomial.aeval (fun ij : Fin n × Fin n => fun A : RMat n => A ij.1 ij.2)).range
lemma aeval_apply_eq (P : MvPolynomial (Fin n × Fin n) ℝ) (A : RMat n) :
    (MvPolynomial.aeval (fun ij : Fin n × Fin n => fun A : RMat n => A ij.1 ij.2) P) A =
      MvPolynomial.eval (fun ij => A ij.1 ij.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p ij hp => simp [hp]
lemma memLp_polyS {f : RMat n → ℝ} (hf : f ∈ polyS n) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp f p (gaussMat n) := by
  obtain ⟨P, rfl⟩ := hf
  have h : (MvPolynomial.aeval (fun ij : Fin n × Fin n => fun A : RMat n => A ij.1 ij.2) P :
      RMat n → ℝ) = fun A => MvPolynomial.eval (fun ij => A ij.1 ij.2) P :=
    funext (aeval_apply_eq P)
  show MemLp ((MvPolynomial.aeval (fun ij : Fin n × Fin n => fun A : RMat n => A ij.1 ij.2) P :
      RMat n → ℝ)) p (gaussMat n)
  rw [h]; exact memLp_mvPolynomial P p hp
lemma entry_mem (i j : Fin n) : (fun A : RMat n => A i j) ∈ polyS n :=
  ⟨MvPolynomial.X (i, j), by simp⟩
lemma const_mem (c : ℝ) : (fun _ : RMat n => c) ∈ polyS n := by
  have : (fun _ : RMat n => c) = algebraMap ℝ (RMat n → ℝ) c := by
    funext A; simp
  rw [this]; exact Subalgebra.algebraMap_mem _ c
lemma sum_mem' {ι : Type*} (s : Finset ι) (f : ι → RMat n → ℝ) (h : ∀ t ∈ s, f t ∈ polyS n) :
    (fun A => ∑ t ∈ s, f t A) ∈ polyS n := by
  have : (fun A => ∑ t ∈ s, f t A) = ∑ t ∈ s, f t := by funext A; simp [Finset.sum_apply]
  rw [this]; exact Subalgebra.sum_mem _ h
lemma prod_mem' {ι : Type*} (s : Finset ι) (f : ι → RMat n → ℝ) (h : ∀ t ∈ s, f t ∈ polyS n) :
    (fun A => ∏ t ∈ s, f t A) ∈ polyS n := by
  have : (fun A => ∏ t ∈ s, f t A) = ∏ t ∈ s, f t := by funext A; simp [Finset.prod_apply]
  rw [this]; exact Subalgebra.prod_mem _ h
lemma det_mem {ι : Type} [Fintype ι] [DecidableEq ι] (M : RMat n → Matrix ι ι ℝ)
    (h : ∀ a b, (fun A => M A a b) ∈ polyS n) : (fun A => (M A).det) ∈ polyS n := by
  simp_rw [Matrix.det_apply']
  exact sum_mem' _ _ (fun σ _ => Subalgebra.mul_mem _ (const_mem _)
    (prod_mem' _ _ (fun i _ => h _ _)))
def MissRow (i : Fin n) (G : RMat n → ℝ) : Prop :=
  ∀ (A : RMat n) (a : Fin n → ℝ), G (Matrix.updateRow A i a) = G A
def RowZero (F : RMat n → ℝ) : Prop :=
  ∀ (i : Fin n) (A : RMat n), Integrable (fun a => F (Matrix.updateRow A i a)) (gvec n) ∧
    ∫ a, F (Matrix.updateRow A i a) ∂gvec n = 0
lemma orth_one (F G : RMat n → ℝ) (hF : RowZero F) (hF2 : MemLp F 2 (gaussMat n))
    (hG : G ∈ polyS n) (i : Fin n) (hGi : MissRow i G) :
    ∫ A, F A * G A ∂gaussMat n = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hint : Integrable (fun A => F A * G A) (gaussMat (m + 1)) :=
      hF2.integrable_mul (memLp_polyS hG 2 (by simp))
    rw [integral_gaussMat_row i _ hint]
    have h0 : ∀ A : RMat (m + 1),
        ∫ a, F (Matrix.updateRow A i a) * G (Matrix.updateRow A i a) ∂gvec (m + 1) = 0 := by
      intro A; simp_rw [hGi A]; rw [integral_mul_const, (hF i A).2, zero_mul]
    simp [h0]
def Dsp (n : ℕ) : Submodule ℝ (RMat n → ℝ) :=
  Submodule.span ℝ {G | G ∈ polyS n ∧ ∃ i, MissRow i G}
lemma Dsp_le {G : RMat n → ℝ} (hG : G ∈ Dsp n) : G ∈ polyS n := by
  have : Dsp n ≤ Subalgebra.toSubmodule (polyS n) := Submodule.span_le.mpr (fun G hG => hG.1)
  exact this hG
lemma orth (F : RMat n → ℝ) (hF : RowZero F) (hF2 : MemLp F 2 (gaussMat n))
    (G : RMat n → ℝ) (hG : G ∈ Dsp n) : ∫ A, F A * G A ∂gaussMat n = 0 := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact orth_one F x hF hF2 hx.1 hx.2.choose hx.2.choose_spec
  | zero => simp
  | add x y hx hy ihx ihy =>
    have ix : Integrable (fun A => F A * x A) (gaussMat n) :=
      hF2.integrable_mul (memLp_polyS (Dsp_le hx) 2 (by simp))
    have iy : Integrable (fun A => F A * y A) (gaussMat n) :=
      hF2.integrable_mul (memLp_polyS (Dsp_le hy) 2 (by simp))
    simp only [Pi.add_apply, mul_add]
    rw [integral_add ix iy, ihx, ihy, add_zero]
  | smul c x hx ih =>
    have : (fun A => F A * (c • x) A) = fun A => c * (F A * x A) := by
      funext A; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, integral_const_mul, ih, mul_zero]
lemma int_split (F G H : RMat n → ℝ) (hF : MemLp F 2 (gaussMat n)) (hG : MemLp G 2 (gaussMat n))
    (hH : MemLp H 2 (gaussMat n)) :
    ∫ A, F A * G A ∂gaussMat n =
      ∫ A, F A * H A ∂gaussMat n + ∫ A, F A * (G - H) A ∂gaussMat n := by
  have i1 : Integrable (fun A => F A * H A) (gaussMat n) := hF.integrable_mul hH
  have i2 : Integrable (fun A => F A * (G - H) A) (gaussMat n) := hF.integrable_mul (hG.sub hH)
  rw [← integral_add i1 i2]
  congr 1; funext A; simp only [Pi.sub_apply]; ring
def sg (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
lemma sg_abs (σ : Equiv.Perm (Fin n)) : |sg σ| = 1 := by
  unfold sg; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
lemma det_rows (A : RMat n) : A.det = ∑ σ : Equiv.Perm (Fin n), sg σ * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
lemma det_sq (A : RMat n) : A.det ^ 2 = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    sg σ * sg τ * ∏ i, (A i (σ i) * A i (τ i)) := by
  rw [sq, det_rows, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [Finset.prod_mul_distrib]; ring
def qH (A : RMat n) : ℝ := ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    sg σ * sg τ * ∏ i, (A i (σ i) * A i (τ i) - if σ i = τ i then 1 else 0)
lemma qH_mem : (fun A : RMat n => qH A) ∈ polyS n := by
  unfold qH
  refine sum_mem' _ _ (fun σ _ => sum_mem' _ _ (fun τ _ => Subalgebra.mul_mem _ (const_mem _)
    (prod_mem' _ _ (fun i _ => Subalgebra.sub_mem _
      (Subalgebra.mul_mem _ (entry_mem _ _) (entry_mem _ _)) (const_mem _)))))
lemma det2_mem : (fun A : RMat n => A.det ^ 2) ∈ polyS n :=
  Subalgebra.pow_mem _ (det_mem (fun A => A) (fun a b => entry_mem a b)) 2
lemma qH_updateRow (A : RMat n) (i : Fin n) (a : Fin n → ℝ) :
    qH (Matrix.updateRow A i a) = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (sg σ * sg τ * ∏ i' ∈ Finset.univ.erase i,
        (A i' (σ i') * A i' (τ i') - if σ i' = τ i' then 1 else 0)) *
        (a (σ i) * a (τ i) - if σ i = τ i then 1 else 0) := by
  unfold qH
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Matrix.updateRow_self]
  rw [Finset.prod_congr rfl (fun i' hi' => by
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi')])]
  ring
lemma qH_rowZero : RowZero (fun A : RMat n => qH A) := by
  intro i A
  simp only [qH_updateRow]
  have hint : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun a : Fin n → ℝ =>
      (sg σ * sg τ * ∏ i' ∈ Finset.univ.erase i,
        (A i' (σ i') * A i' (τ i') - if σ i' = τ i' then 1 else 0)) *
        (a (σ i) * a (τ i) - if σ i = τ i then 1 else 0)) (gvec n) :=
    fun σ τ => ((int2 _ _).sub (integrable_const _)).const_mul _
  refine ⟨integrable_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hint σ τ)), ?_⟩
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hint σ τ))]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [integral_finsetSum _ (fun τ _ => hint σ τ)]
  refine Finset.sum_eq_zero (fun τ _ => ?_)
  rw [integral_const_mul, integral_sub (int2 _ _) (integrable_const _), mom2]
  simp
def minorFn (s : Finset (Fin n)) (A : RMat n) : ℝ :=
  ((A * Aᵀ).submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det
lemma minorFn_mem (s : Finset (Fin n)) : minorFn s ∈ polyS n := by
  show (fun A : RMat n => ((A * Aᵀ).submatrix (Subtype.val : s → Fin n)
    (Subtype.val : s → Fin n)).det) ∈ polyS n
  refine det_mem (fun A => (A * Aᵀ).submatrix (Subtype.val : s → Fin n) Subtype.val)
    (fun x y => ?_)
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_mem' _ _ (fun k _ => Subalgebra.mul_mem _ (entry_mem _ _) (entry_mem _ _))
lemma minorFn_miss (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) : MissRow i (minorFn s) := by
  intro A a
  unfold minorFn
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hx : (x : Fin n) ≠ i := fun h => hi (h ▸ x.2)
  have hy : (y : Fin n) ≠ i := fun h => hi (h ▸ y.2)
  simp [Matrix.updateRow_ne hx, Matrix.updateRow_ne hy]
lemma coeff_minor (A : RMat n) (m : ℕ) (hm : m < n) :
    (A * Aᵀ).charpoly.coeff (m + 1) = (-1) ^ (n - (m + 1)) *
      ∑ s ∈ Finset.univ.powersetCard (n - (m + 1)), minorFn s A := by
  have h := Matrix.charpoly_coeff_eq_sum_minors (A * Aᵀ) (n - (m + 1)) (by simp)
  simp only [Fintype.card_fin] at h
  have e : n - (n - (m + 1)) = m + 1 := by omega
  rw [e] at h
  rw [h]; rfl
lemma witness_decomp (A : RMat n) : witness A = A.det ^ 2 + ∑ m ∈ Finset.range n,
    ∑ s ∈ Finset.univ.powersetCard (n - (m + 1)),
      ((-1 : ℝ) ^ n * ((m + 1).factorial : ℝ) * (-1) ^ (n - (m + 1))) * minorFn s A := by
  unfold witness
  rw [Matrix.charpoly_mul_comm, lagL_eq_sum _ (n + 1)
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp), Finset.sum_range_succ']
  have h0 : (-1 : ℝ) ^ n * (A * Aᵀ).charpoly.coeff 0 = A.det ^ 2 := by
    have hd := Matrix.det_eq_sign_charpoly_coeff (A * Aᵀ)
    simp only [Fintype.card_fin] at hd
    rw [← hd, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [mul_add, Finset.mul_sum]
  have h1 : ∀ m ∈ Finset.range n, (-1 : ℝ) ^ n * (((m + 1).factorial : ℝ) *
      (A * Aᵀ).charpoly.coeff (m + 1)) = ∑ s ∈ Finset.univ.powersetCard (n - (m + 1)),
      ((-1 : ℝ) ^ n * ((m + 1).factorial : ℝ) * (-1) ^ (n - (m + 1))) * minorFn s A := by
    intro m hm
    rw [coeff_minor A m (Finset.mem_range.mp hm)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => by ring)
  rw [Finset.sum_congr rfl h1]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [h0, add_comm]
lemma wdiff_mem : (fun A : RMat n => witness A) - (fun A => A.det ^ 2) ∈ Dsp n := by
  have : (fun A : RMat n => witness A) - (fun A => A.det ^ 2) =
      ∑ m ∈ Finset.range n, ∑ s ∈ Finset.univ.powersetCard (n - (m + 1)),
        ((-1 : ℝ) ^ n * ((m + 1).factorial : ℝ) * (-1) ^ (n - (m + 1))) • minorFn s := by
    funext A; simp [witness_decomp A, Finset.sum_apply, smul_eq_mul]
  rw [this]
  refine Submodule.sum_mem _ (fun m hm => Submodule.sum_mem _ (fun s hs =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨minorFn_mem s, ?_⟩)))
  have hcard : s.card < n := by
    rw [(Finset.mem_powersetCard.mp hs).2]; have := Finset.mem_range.mp hm; omega
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra h; push_neg at h
    have : s = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard; omega
  exact ⟨i, minorFn_miss s i hi⟩
def hT (σ τ : Equiv.Perm (Fin n)) (C : Finset (Fin n)) (A : RMat n) : ℝ :=
  (∏ i ∈ C, (A i (σ i) * A i (τ i) - if σ i = τ i then 1 else 0)) *
    ∏ i ∈ Finset.univ \ C, (if σ i = τ i then (1 : ℝ) else 0)
lemma hT_mem (σ τ : Equiv.Perm (Fin n)) (C : Finset (Fin n)) : hT σ τ C ∈ polyS n := by
  show (fun A : RMat n => (∏ i ∈ C, (A i (σ i) * A i (τ i) - if σ i = τ i then 1 else 0)) *
    ∏ i ∈ Finset.univ \ C, (if σ i = τ i then (1 : ℝ) else 0)) ∈ polyS n
  exact Subalgebra.mul_mem _ (prod_mem' _ _ (fun i _ => Subalgebra.sub_mem _
      (Subalgebra.mul_mem _ (entry_mem _ _) (entry_mem _ _)) (const_mem _)))
    (prod_mem' _ _ (fun i _ => const_mem _))
lemma hT_miss (σ τ : Equiv.Perm (Fin n)) (C : Finset (Fin n)) (i : Fin n) (hi : i ∉ C) :
    MissRow i (hT σ τ C) := by
  intro A a
  unfold hT
  congr 1
  refine Finset.prod_congr rfl (fun i' hi' => ?_)
  have : i' ≠ i := fun h => hi (h ▸ hi')
  rw [Matrix.updateRow_ne this]
lemma det2_decomp (A : RMat n) : A.det ^ 2 - qH A = ∑ σ : Equiv.Perm (Fin n),
    ∑ τ : Equiv.Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ,
      (sg σ * sg τ) * hT σ τ C A := by
  rw [det_sq]; unfold qH
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [← Finset.mul_sum, ← mul_sub]
  congr 1
  have hx : ∏ i, (A i (σ i) * A i (τ i)) = ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
      hT σ τ C A := by
    have := Finset.prod_add (fun i => A i (σ i) * A i (τ i) - if σ i = τ i then 1 else 0)
      (fun i => if σ i = τ i then (1 : ℝ) else 0) Finset.univ
    simp only [sub_add_cancel] at this
    exact this
  rw [hx, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self _)]
  simp [hT]
lemma det2_diff_mem : (fun A : RMat n => A.det ^ 2) - (fun A => qH A) ∈ Dsp n := by
  have : (fun A : RMat n => A.det ^ 2) - (fun A => qH A) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ,
          (sg σ * sg τ) • hT σ τ C := by
    funext A; simp only [Pi.sub_apply, det2_decomp A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [this]
  refine Submodule.sum_mem _ (fun σ _ => Submodule.sum_mem _ (fun τ _ => Submodule.sum_mem _
    (fun C hC => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT_mem σ τ C, ?_⟩))))
  obtain ⟨hne, -⟩ := Finset.mem_erase.mp hC
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by
    by_contra h; push_neg at h
    exact hne (Finset.eq_univ_of_forall h)
  exact ⟨i, hT_miss σ τ C i hi⟩
end Alg
section Count
variable {n : ℕ}
open Equiv
def RR (j k l m : Fin n) : ℝ := (if j = l ∧ k = m then 1 else 0) + (if j = m ∧ k = l then 1 else 0)
lemma integral_qH_det2 : ∫ A, qH A * A.det ^ 2 ∂gaussMat n =
    ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n),
      (sg σ * sg τ * (sg σ' * sg τ')) * ∏ i, RR (σ' i) (τ' i) (σ i) (τ i) := by
  have hg : gaussMat n = Measure.pi (fun _ : Fin n => gvec n) := rfl
  have hpt : (fun A : RMat n => qH A * A.det ^ 2) = fun A => ∑ σ : Perm (Fin n),
      ∑ τ : Perm (Fin n), ∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n),
      (sg σ * sg τ * (sg σ' * sg τ')) * ∏ i, ((A i (σ i) * A i (τ i) -
        if σ i = τ i then 1 else 0) * (A i (σ' i) * A i (τ' i))) := by
    funext A; unfold qH; rw [det_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_); rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun τ _ => ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ' _ => ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ' _ => ?_); simp only [Finset.prod_mul_distrib]; ring
  rw [hpt]
  have hi : ∀ σ τ σ' τ' : Perm (Fin n), Integrable (fun A : RMat n =>
      (sg σ * sg τ * (sg σ' * sg τ')) * ∏ i, ((A i (σ i) * A i (τ i) -
        if σ i = τ i then 1 else 0) * (A i (σ' i) * A i (τ' i))))
      (gaussMat n) := fun σ τ σ' τ' =>
    (Integrable.fintype_prod (f := fun i (a : Fin n → ℝ) => (a (σ i) * a (τ i) -
      if σ i = τ i then 1 else 0) * (a (σ' i) * a (τ' i))) (fun i => rowInt_int _ _ _ _)).const_mul _
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => integrable_finsetSum _
    (fun σ' _ => integrable_finsetSum _ (fun τ' _ => hi σ τ σ' τ'))))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [integral_finsetSum _ (fun τ _ => integrable_finsetSum _
    (fun σ' _ => integrable_finsetSum _ (fun τ' _ => hi σ τ σ' τ')))]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [integral_finsetSum _ (fun σ' _ => integrable_finsetSum _ (fun τ' _ => hi σ τ σ' τ'))]
  refine Finset.sum_congr rfl (fun σ' _ => ?_)
  rw [integral_finsetSum _ (fun τ' _ => hi σ τ σ' τ')]
  refine Finset.sum_congr rfl (fun τ' _ => ?_)
  rw [integral_const_mul]
  congr 1
  exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin n => gvec n)
    (fun i (a : Fin n → ℝ) => (a (σ i) * a (τ i) -
      if σ i = τ i then 1 else 0) * (a (σ' i) * a (τ' i)))).trans
    (Finset.prod_congr rfl (fun i _ => rowInt _ _ _ _))
abbrev PP (C : Finset (Fin n)) (σ τ σ' τ' : Perm (Fin n)) : Prop :=
  (∀ i ∈ C, σ' i = σ i ∧ τ' i = τ i) ∧ (∀ i ∈ Finset.univ \ C, σ' i = τ i ∧ τ' i = σ i)
abbrev QQ (C : Finset (Fin n)) (σ τ : Perm (Fin n)) : Prop :=
  ∀ i, (i ∈ C ↔ σ.symm (τ i) ∈ C)
lemma prodRR_eq (σ τ σ' τ' : Perm (Fin n)) : ∏ i, RR (σ' i) (τ' i) (σ i) (τ i) =
    ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset, (if PP C σ τ σ' τ' then (1 : ℝ) else 0) := by
  unfold RR
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  by_cases h : PP C σ τ σ' τ'
  · rw [if_pos h, Finset.prod_eq_one (fun i hi => if_pos (h.1 i hi)),
      Finset.prod_eq_one (fun i hi => if_pos (h.2 i hi)), mul_one]
  · rw [if_neg h]
    rcases not_and_or.mp h with hA | hB
    · push_neg at hA
      obtain ⟨i, hi, hne⟩ := hA
      rw [Finset.prod_eq_zero hi (if_neg (fun h' => hne h'.1 h'.2)), zero_mul]
    · push_neg at hB
      obtain ⟨i, hi, hne⟩ := hB
      rw [Finset.prod_eq_zero hi (if_neg (fun h' => hne h'.1 h'.2)), mul_zero]
lemma PP_QQ {C : Finset (Fin n)} {σ τ σ' τ' : Perm (Fin n)} (h : PP C σ τ σ' τ') : QQ C σ τ := by
  intro i
  have hc : σ (σ.symm (τ i)) = τ i := σ.apply_symm_apply _
  constructor
  · intro hi
    by_contra hc'
    have h1 := h.2 (σ.symm (τ i)) (by simp [hc'])
    have h2 := h.1 i hi
    have : τ' (σ.symm (τ i)) = τ' i := by rw [h1.2, hc, h2.2]
    have := τ'.injective this
    exact hc' (by rw [this]; exact hi)
  · intro hc'
    by_contra hi
    have h1 := h.1 (σ.symm (τ i)) hc'
    have h2 := h.2 i (by simp [hi])
    have : σ' (σ.symm (τ i)) = σ' i := by rw [h1.1, hc, h2.1]
    have := σ'.injective this
    exact hi (by rw [← this]; exact hc')
lemma inner_le (C : Finset (Fin n)) (σ τ : Perm (Fin n)) :
    ∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n), (if PP C σ τ σ' τ' then (1 : ℝ) else 0) ≤
      if QQ C σ τ then 1 else 0 := by
  rw [← Finset.sum_product' (f := fun σ' τ' => if PP C σ τ σ' τ' then (1 : ℝ) else 0)]
  rw [Finset.sum_boole]
  by_cases hQ : QQ C σ τ
  · rw [if_pos hQ]
    have : (Finset.filter (fun x : Perm (Fin n) × Perm (Fin n) => PP C σ τ x.1 x.2)
        (Finset.univ ×ˢ Finset.univ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have key : ∀ i, a.1 i = b.1 i ∧ a.2 i = b.2 i := by
        intro i
        by_cases hi : i ∈ C
        · exact ⟨(ha'.1 i hi).1.trans (hb'.1 i hi).1.symm, (ha'.1 i hi).2.trans (hb'.1 i hi).2.symm⟩
        · have hi' : i ∈ Finset.univ \ C := by simp [hi]
          exact ⟨(ha'.2 i hi').1.trans (hb'.2 i hi').1.symm,
            (ha'.2 i hi').2.trans (hb'.2 i hi').2.symm⟩
      exact Prod.ext (Equiv.ext (fun i => (key i).1)) (Equiv.ext (fun i => (key i).2))
    exact_mod_cast this
  · rw [if_neg hQ]
    have : Finset.filter (fun x : Perm (Fin n) × Perm (Fin n) => PP C σ τ x.1 x.2)
        (Finset.univ ×ˢ Finset.univ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p _ hp => hQ (PP_QQ hp))
    rw [this]; simp
lemma sum_QQ (C : Finset (Fin n)) : ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
    (if QQ C σ τ then (1 : ℝ) else 0) = (n.factorial : ℝ) *
      ((Finset.univ.filter (fun π : Perm (Fin n) => ∀ i, (i ∈ C ↔ π i ∈ C))).card : ℝ) := by
  have h1 : ∀ σ : Perm (Fin n), ∑ τ : Perm (Fin n), (if QQ C σ τ then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun π : Perm (Fin n) => ∀ i, (i ∈ C ↔ π i ∈ C))).card : ℝ) := by
    intro σ
    rw [← Finset.sum_boole]
    exact Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ (fun τ => by
      simp only [QQ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.coe_mulLeft]
      exact if_congr Iff.rfl rfl rfl)
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
lemma card_stab_le (C : Finset (Fin n)) :
    (Finset.univ.filter (fun π : Perm (Fin n) => ∀ i, (i ∈ C ↔ π i ∈ C))).card ≤
      C.card.factorial * (n - C.card).factorial := by
  rw [← Fintype.card_subtype]
  let f : {π : Perm (Fin n) // ∀ i, (i ∈ C ↔ π i ∈ C)} →
      Perm {x // x ∈ C} × Perm {x // x ∉ C} :=
    fun π => (π.1.subtypePerm (fun x => (π.2 x).symm),
      π.1.subtypePerm (fun x => not_congr (π.2 x).symm))
  have hf : Function.Injective f := by
    intro π1 π2 h
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hx : x ∈ C
    · have := congrArg (fun p => (p.1 ⟨x, hx⟩ : Fin n)) h
      simpa [f] using this
    · have := congrArg (fun p => (p.2 ⟨x, hx⟩ : Fin n)) h
      simpa [f] using this
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_coe] using this
lemma sum_C : ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
    (n.factorial : ℝ) * ((C.card.factorial * (n - C.card).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
  rw [Finset.sum_powerset_apply_card
    (fun m => (n.factorial : ℝ) * ((m.factorial * (n - m).factorial : ℕ) : ℝ))]
  rw [Finset.card_univ, Fintype.card_fin]
  have h : ∀ m ∈ Finset.range (n + 1), (n.choose m) •
      ((n.factorial : ℝ) * ((m.factorial * (n - m).factorial : ℕ) : ℝ)) =
        (n.factorial : ℝ) * (n.factorial : ℝ) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have e := Nat.choose_mul_factorial_mul_factorial hmn
    rw [nsmul_eq_mul]
    have e' : ((n.choose m : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ) * (((n - m).factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast e
    push_cast
    linear_combination (n.factorial : ℝ) * e'
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.factorial_succ]
  push_cast; ring
lemma S_le : ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n),
      (sg σ * sg τ * (sg σ' * sg τ')) * ∏ i, RR (σ' i) (τ' i) (σ i) (τ i) ≤
      (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
  have hRR : ∀ j k l m : Fin n, 0 ≤ RR j k l m := fun j k l m => by
    unfold RR; positivity
  calc _ ≤ ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n),
        ∏ i, RR (σ' i) (τ' i) (σ i) (τ i) := by
        refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun τ _ =>
          Finset.sum_le_sum (fun σ' _ => Finset.sum_le_sum (fun τ' _ => ?_))))
        refine mul_le_of_le_one_left (Finset.prod_nonneg (fun i _ => hRR _ _ _ _)) ?_
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_mul, sg_abs, sg_abs, sg_abs, sg_abs]; norm_num
    _ = ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n), (if PP C σ τ σ' τ' then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
        simp_rw [prodRR_eq σ τ]
        calc (∑ σ' : Perm (Fin n), ∑ τ' : Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
              (if PP C σ τ σ' τ' then (1 : ℝ) else 0))
            = ∑ σ' : Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
              ∑ τ' : Perm (Fin n), (if PP C σ τ σ' τ' then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl (fun σ' _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
    _ ≤ ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
        (if QQ C σ τ then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun τ _ =>
          Finset.sum_le_sum (fun C _ => inner_le C σ τ)))
    _ = ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset, ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        (if QQ C σ τ then (1 : ℝ) else 0) := by
        calc (∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
              (if QQ C σ τ then (1 : ℝ) else 0))
            = ∑ σ : Perm (Fin n), ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
              ∑ τ : Perm (Fin n), (if QQ C σ τ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl (fun σ _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
    _ = ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset, (n.factorial : ℝ) *
        ((Finset.univ.filter (fun π : Perm (Fin n) => ∀ i, (i ∈ C ↔ π i ∈ C))).card : ℝ) :=
        Finset.sum_congr rfl (fun C _ => sum_QQ C)
    _ ≤ ∑ C ∈ (Finset.univ : Finset (Fin n)).powerset,
        (n.factorial : ℝ) * ((C.card.factorial * (n - C.card).factorial : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun C _ => ?_)
        gcongr
        exact_mod_cast card_stab_le C
    _ = _ := sum_C
end Count
theorem main (n : ℕ) :
    Measurable (fun A : RMat n => witness A) ∧
    Integrable (fun A : RMat n => witness A ^ 2) (gaussMat n) ∧
    ∫ A, witness A ^ 2 ∂gaussMat n ≤ (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
  have hq2 : MemLp (fun A : RMat n => witness A) 2 (gaussMat n) := memLp_witness n 2 (by simp)
  refine ⟨(show Continuous (fun A : Fin n → Fin n → ℝ => witness (n := n) A) from
    continuous_witness n).measurable, hq2.integrable_sq, ?_⟩
  have hd2 : MemLp (fun A : RMat n => A.det ^ 2) 2 (gaussMat n) := memLp_polyS det2_mem 2 (by simp)
  have hh2 : MemLp (fun A : RMat n => qH A) 2 (gaussMat n) := memLp_polyS qH_mem 2 (by simp)
  have hqrow : RowZero (fun A : RMat n => witness A) := fun i A => integral_witness_updateRow A i
  have s1 : ∫ A, witness A * witness A ∂gaussMat n = ∫ A, witness A * A.det ^ 2 ∂gaussMat n := by
    have := int_split _ _ _ hq2 hq2 hd2
    rw [orth _ hqrow hq2 _ wdiff_mem, add_zero] at this
    exact this
  have s2 : ∫ A, witness A * A.det ^ 2 ∂gaussMat n = ∫ A, witness A * qH A ∂gaussMat n := by
    have := int_split _ _ _ hq2 hd2 hh2
    rw [orth _ hqrow hq2 _ det2_diff_mem, add_zero] at this
    exact this
  have s3 : ∫ A, qH A * witness A ∂gaussMat n = ∫ A, qH A * A.det ^ 2 ∂gaussMat n := by
    have := int_split _ _ _ hh2 hq2 hd2
    rw [orth _ qH_rowZero hh2 _ wdiff_mem, add_zero] at this
    exact this
  have e : ∫ A, witness A ^ 2 ∂gaussMat n = ∫ A, qH A * A.det ^ 2 ∂gaussMat n := by
    have h1 : ∫ A, witness A ^ 2 ∂gaussMat n = ∫ A, witness A * witness A ∂gaussMat n := by
      congr 1; funext A; ring
    have h2 : ∫ A, witness A * qH A ∂gaussMat n = ∫ A, qH A * witness A ∂gaussMat n := by
      congr 1; funext A; ring
    rw [h1, s1, s2, h2, s3]
  rw [e, integral_qH_det2]
  exact S_le
end QMatVecLB.CO2.SQ
end
open QMatVecLB.CO2 in
theorem solution (n : ℕ) :
    Measurable (fun A : RMat n => witness A) ∧
    Integrable (fun A : RMat n => witness A ^ 2) (gaussMat n) ∧
    ∫ A, witness A ^ 2 ∂gaussMat n ≤ (n.factorial : ℝ) * ((n + 1).factorial : ℝ) :=
  QMatVecLB.CO2.SQ.main n
