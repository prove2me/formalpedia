-- Prove2me | solution 1 for GlobalTheory.T.dominatesLinearFormsOnBalancedForms_cm
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T19:17:33.954566+00:00
-- url     : https://prove2.me/submissions/4d3ae208-ab45-4528-8f80-c39607a9957e

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot

set_option autoImplicit false

open Module
noncomputable section

private lemma rational_expansion {V : Type} [AddCommGroup V] [Module ℚ V]
    {ι : Type} [Fintype ι] (b : Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) (x y : V) :
    B x y = ∑ i, ∑ j, (b.repr x i) * ((b.repr y j) * B (b i) (b j)) := by
  calc
    _ = B (∑ i, (b.repr x i) • b i) (∑ j, (b.repr y j) • b j) :=
      congrArg₂ (fun u v => B u v) (b.sum_repr x).symm (b.sum_repr y).symm
    _ = _ := by
      rw [LinearMap.map_sum₂]
      simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma rational_diag_expansion {V : Type} [AddCommGroup V] [Module ℚ V]
    {ι : Type} [Fintype ι] (b : Basis ι ℚ V)
    (A : LinearMap.BilinForm ℚ V) (hA : A.IsOrthoᵢ b) (x y : V) :
    A x y = ∑ i, A (b i) (b i) * (b.repr x i) * (b.repr y i) := by
  classical
  rw [rational_expansion b A]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hA (Ne.symm hji)]
    ring
  · simp

private lemma rational_dominance {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A B : LinearMap.BilinForm ℚ V)
    (hA : ∀ x, x ≠ 0 → 0 < A x x) : ∃ C : ℕ, ∀ x, B x x ≤ C * A x x := by
  classical
  let S := A + A.flip
  have hS : LinearMap.IsSymm S := by
    constructor
    intro x y
    change A x y + A y x = A y x + A x y
    exact add_comm _ _
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hS
  let n := Module.finrank ℚ V
  let d : Fin n → ℚ := fun i => S (b i) (b i)
  have hd (i : Fin n) : 0 < d i := by
    change 0 < A (b i) (b i) + A (b i) (b i)
    have h := hA _ (b.ne_zero i)
    linarith
  let bound : Fin n → Fin n → ℚ := fun i j => |B (b i) (b j)| / d i + |B (b i) (b j)| / d j
  have hbound (i j) : 0 ≤ bound i j := by
    exact add_nonneg (div_nonneg (abs_nonneg _) (hd i).le) (div_nonneg (abs_nonneg _) (hd j).le)
  let total : ℚ := ∑ i, ∑ j, bound i j
  obtain ⟨N, hN⟩ := exists_nat_ge total
  have hNij (i j) : bound i j ≤ (N : ℚ) := by
    have h₁ := Finset.single_le_sum (f := bound i) (fun j _ => hbound i j) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun i => ∑ j, bound i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hbound i j) (Finset.mem_univ i)
    exact h₁.trans (h₂.trans hN)
  refine ⟨4 * n * N, ?_⟩
  intro x
  let a (i : Fin n) := b.repr x i
  have hterm (i j : Fin n) :
      a i * (a j * B (b i) (b j)) ≤ (N : ℚ) * (d i * a i ^ 2 + d j * a j ^ 2) := by
    have hi : |B (b i) (b j)| ≤ (N : ℚ) * d i := (div_le_iff₀ (hd i)).mp <|
      (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (hd j).le)).trans (hNij i j)
    have hj : |B (b i) (b j)| ≤ (N : ℚ) * d j := (div_le_iff₀ (hd j)).mp <|
      (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (hd i).le)).trans (hNij i j)
    have hp : |a i| * |a j| ≤ a i ^ 2 + a j ^ 2 := by
      nlinarith [sq_nonneg (|a i| - |a j|), sq_abs (a i), sq_abs (a j),
        sq_nonneg (a i), sq_nonneg (a j)]
    calc
      _ ≤ |a i * (a j * B (b i) (b j))| := le_abs_self _
      _ = |B (b i) (b j)| * (|a i| * |a j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |B (b i) (b j)| * (a i ^ 2 + a j ^ 2) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ ≤ (N : ℚ) * (d i * a i ^ 2 + d j * a j ^ 2) := by
        linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (a i)),
          mul_le_mul_of_nonneg_right hj (sq_nonneg (a j))]
  rw [rational_expansion b B]
  calc
    _ ≤ ∑ i, ∑ j, (N : ℚ) * (d i * a i ^ 2 + d j * a j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (4 * n * N : ℕ) * A x x := by
      have hdiag : ∑ i, d i * a i ^ 2 = 2 * A x x := by
        have h := rational_diag_expansion b S hb x x
        change A x x + A x x = _ at h
        simp only [pow_two, ← mul_assoc, d, a]
        linarith
      let v (i : Fin n) := d i * a i ^ 2
      change ∑ i, ∑ j, (N : ℚ) * (v i + v j) = _
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat]
      change (n : ℚ) * (N * ∑ i, v i) + (n : ℚ) * (N * ∑ i, v i) = _
      rw [show ∑ i, v i = _ from hdiag]
      ring

private lemma clear_rat_coordinates {ι : Type} [Finite ι] (x : ι → ℚ) :
    ∃ (d : ℤ) (z : ι → ℤ), d ≠ 0 ∧ ∀ i, (z i : ℚ) = (d : ℚ) * x i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z hz using hd
  exact ⟨d, z, nonZeroDivisors.coe_ne_zero d, fun i => hz i⟩

private def coeffForm {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (L : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) :
    LinearMap.BilinForm ℚ (ι → ℚ) :=
  Matrix.toLinearMap₂' ℚ (Matrix.of fun i j => (L (Matrix.toBilin b (Matrix.single i j 1)) : ℚ))

private lemma coeffForm_apply {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (L : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (x y : ι → ℚ) :
    coeffForm b L x y = ∑ i, ∑ j, x i * ((L (Matrix.toBilin b (Matrix.single i j 1)) : ℚ) * y j) := by
  unfold coeffForm
  rw [Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]

private lemma form_eval_coeff {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (L : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (β : LinearMap.BilinForm ℤ X) :
    (L β : ℚ) = ∑ i, ∑ j, (L (Matrix.toBilin b (Matrix.single i j 1)) : ℚ) * (β (b i) (b j) : ℚ) := by
  have h := Matrix.matrix_eq_sum_single (β.toMatrix b)
  have hh := congrArg (fun M => L (Matrix.toBilin b M)) h
  simp only [Matrix.toBilin_toMatrix, map_sum] at hh
  have hs (i j : ι) (a : ℤ) : Matrix.single i j a = a • Matrix.single i j 1 := by
    ext k l
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [Matrix.single_apply, hk, hl]
  rw [hh]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j ((β.toMatrix b) i j), map_smul, map_smul, smul_eq_mul, Int.cast_mul,
    LinearMap.BilinForm.toMatrix_apply, mul_comm]

private lemma rat_cast_quad_eval {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (β : LinearMap.BilinForm ℤ X) (z : ι → ℤ) :
    let B : LinearMap.BilinForm ℚ (ι → ℚ) := Matrix.toLinearMap₂' ℚ (Matrix.of fun i j => (β (b i) (b j) : ℚ))
    let x := ∑ i, (z i) • b i
    B (fun i => (z i : ℚ)) (fun i => (z i : ℚ)) = (β x x : ℚ) := by
  dsimp
  rw [LinearMap.map_sum₂]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl

private lemma rat_matrix_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (β : LinearMap.BilinForm ℤ X) (hβ : ∀ y, 0 ≤ β y y) :
    ∀ x : ι → ℚ, 0 ≤ (Matrix.toLinearMap₂' ℚ (Matrix.of fun i j => (β (b i) (b j) : ℚ))) x x := by
  intro x
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := Matrix.toLinearMap₂' ℚ (Matrix.of fun i j => (β (b i) (b j) : ℚ))
  obtain ⟨d, z, hd, hz⟩ := clear_rat_coordinates x
  have he : (fun i => (z i : ℚ)) = (d : ℚ) • x := funext hz
  have hq := rat_cast_quad_eval b β z
  change B _ _ = _ at hq
  simp only [he, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two] at hq
  have hd2 : 0 < (d : ℚ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hd)
  have h' : 0 ≤ (d : ℚ) ^ 2 * B x x := by
    rw [hq]
    exact_mod_cast hβ (∑ i, z i • b i)
  exact nonneg_of_mul_nonneg_right h' hd2

private lemma coeff_positive {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (L : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ)
    (hL : ∀ f : Module.Dual ℤ X, f ≠ 0 → 0 < L (f.smulRight f)) :
    ∀ x, x ≠ 0 → 0 < coeffForm b L x x := by
  intro x hx
  obtain ⟨d, z, hd, hz⟩ := clear_rat_coordinates x
  have he : (fun i => (z i : ℚ)) = (d : ℚ) • x := funext hz
  let f := b.constr ℤ z
  have hf (i : ι) : f (b i) = z i := b.constr_basis ℤ z i
  have hf0 : f ≠ 0 := by
    intro hzero
    have hdz : (fun i => (z i : ℚ)) = 0 := by
      funext i
      rw [← hf i, hzero, LinearMap.zero_apply, Int.cast_zero, Pi.zero_apply]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    exact hx ((smul_eq_zero.mp (he.symm.trans hdz)).resolve_left hd')
  have hq : coeffForm b L (fun i => (z i : ℚ)) (fun i => (z i : ℚ)) = (L (f.smulRight f) : ℚ) := by
    rw [form_eval_coeff b L (f.smulRight f), coeffForm_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, hf, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [he, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two] at hq
  have hd2 : 0 < (d : ℚ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hd)
  have h' : 0 < (d : ℚ) ^ 2 * coeffForm b L x x := by
    rw [hq]
    exact_mod_cast hL f hf0
  exact pos_of_mul_pos_right h' hd2.le

private lemma dominance_on_forms {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]
    (b : Basis ι ℤ X) (L M : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ)
    (hL : ∀ f : Module.Dual ℤ X, f ≠ 0 → 0 < L (f.smulRight f)) :
    ∃ C : ℕ, ∀ β : LinearMap.BilinForm ℤ X, (∀ x y, β x y = β y x) → (∀ x, 0 ≤ β x x) →
      M β ≤ C * L β := by
  classical
  obtain ⟨C, hC⟩ := rational_dominance (coeffForm b L) (coeffForm b M) (coeff_positive b L hL)
  refine ⟨C, fun β hsym hβ => ?_⟩
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := Matrix.toLinearMap₂' ℚ (Matrix.of fun i j => (β (b i) (b j) : ℚ))
  let v := Pi.basisFun ℚ ι
  have hB (i j : ι) : B (v i) (v j) = (β (b i) (b j) : ℚ) := by
    rw [show v i = Pi.single i 1 from Pi.basisFun_apply _ _ i,
      show v j = Pi.single j 1 from Pi.basisFun_apply _ _ j]
    dsimp only [B]
    rw [Matrix.toLinearMap₂'_apply']
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, mul_ite]
  have hsymB : LinearMap.IsSymm B := (LinearMap.BilinForm.isSymm_iff).1 <|
    (LinearMap.BilinForm.isSymm_iff_basis v).2 fun i j => by rw [hB, hB, hsym]
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymB
  let q (k : Fin (Module.finrank ℚ (ι → ℚ))) := B (w k) (w k)
  let u (k : Fin (Module.finrank ℚ (ι → ℚ))) (i : ι) := w.repr (v i) k
  have hq (k) : 0 ≤ q k := rat_matrix_nonneg b β hβ (w k)
  have hβij (i j : ι) : (β (b i) (b j) : ℚ) = ∑ k, q k * u k i * u k j :=
    (hB i j).symm.trans (rational_diag_expansion w B hw (v i) (v j))
  have heval (T : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) :
      (T β : ℚ) = ∑ k, q k * coeffForm b T (u k) (u k) := by
    rw [form_eval_coeff b T β]
    simp_rw [hβij, coeffForm_apply, Finset.mul_sum]
    let summand (i j : ι) (k : Fin (Module.finrank ℚ (ι → ℚ))) : ℚ :=
      (T (Matrix.toBilin b (Matrix.single i j 1)) : ℚ) * (q k * u k i * u k j)
    calc
      ∑ i, ∑ j, ∑ k, summand i j k = ∑ i, ∑ k, ∑ j, summand i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, summand i j k := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by dsimp [summand]; ring
  have hineq : (M β : ℚ) ≤ (C : ℚ) * (L β : ℚ) := by
    rw [heval, heval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ q k * ((C : ℚ) * coeffForm b L (u k) (u k)) := mul_le_mul_of_nonneg_left (hC _) (hq k)
      _ = _ := by ring
  exact_mod_cast hineq

open NumberField Module

noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

private lemma trace_conj (z : E) :
    Algebra.trace ℚ E (IsCMField.complexConj E z) = Algebra.trace ℚ E z := by
  let e : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  exact Algebra.trace_eq_of_algEquiv e z

private lemma trace_conj_mul_pos {z : E} (hz : z ≠ 0) :
    0 < Algebra.trace ℚ E (z * IsCMField.complexConj E z) := by
  classical
  have key : ((Algebra.trace ℚ E (z * IsCMField.complexConj E z) : ℚ) : ℝ) =
      ∑ σ : E →ₐ[ℚ] ℂ, Complex.normSq (σ z) := by
    have h := trace_eq_sum_embeddings (K := ℚ) (L := E) ℂ
      (x := z * IsCMField.complexConj E z)
    change ((Algebra.trace ℚ E (z * IsCMField.complexConj E z) : ℚ) : ℂ) = _ at h
    have hh := congrArg Complex.re h
    simp only [Complex.ratCast_re, Complex.re_sum] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : σ (IsCMField.complexConj E z) = (starRingEnd ℂ) (σ z) :=
      IsCMField.complexEmbedding_complexConj E (σ : E →+* ℂ) z
    rw [map_mul, hσ, Complex.mul_conj, Complex.ofReal_re]
  rw [← Rat.cast_pos (K := ℝ), key]
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨(RingHom.equivRatAlgHom _ _) (Classical.choice inferInstance)⟩
  exact Finset.sum_pos (fun σ _ => Complex.normSq_pos.mpr ((map_ne_zero σ).mpr hz)) Finset.univ_nonempty

private lemma sum_basis_mul_traceDual (E : Type) [Field E] [NumberField E] :
    ∑ i, integralBasis E i * (integralBasis E).traceDual i = 1 := by
  classical
  let b := integralBasis E
  have htrace (z : E) : Algebra.trace ℚ E z =
      ∑ i, Algebra.trace ℚ E (z * b i * b.traceDual i) := by
    rw [Algebra.trace_eq_matrix_trace b z, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
    have hh := (b.traceDual).traceDual_repr_apply (z * b i) i
    simpa only [b.traceDual_traceDual, Algebra.traceForm_apply] using hh
  apply sub_eq_zero.mp
  apply (traceForm_nondegenerate ℚ E).1
  intro z
  rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum, htrace z]
  exact Finset.sum_congr rfl fun i _ => congrArg (Algebra.trace ℚ E) (by ring)

private abbrev IntBasisIndex (E : Type) [Field E] [NumberField E] :=
  Free.ChooseBasisIndex ℤ (𝓞 E)

private lemma integral_trace_dual (E : Type) [Field E] [NumberField E] :
    ∃ (d : ℤ) (t : IntBasisIndex E → 𝓞 E), 0 < d ∧
      ∀ i, algebraMap (𝓞 E) E (t i) = (d : E) * (integralBasis E).traceDual i := by
  classical
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 E) (nonZeroDivisors ℤ)) (integralBasis E).traceDual
  choose t ht using h
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ⟨d * d, fun i => d • t i, mul_self_pos.mpr hd0, ?_⟩
  intro i
  have hti := ht i
  change _ = (algebraMap ℤ (𝓞 E) d : 𝓞 E) • _ at hti
  simp only [Algebra.smul_def] at hti
  rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E] at hti
  rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, hti, mul_assoc]
  have hdmap : (algebraMap ℤ E) d = (d : E) := map_intCast _ _
  rw [hdmap]

section Average
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]

private def traceLift (f : Module.Dual ℤ X) (x : X) : E :=
  ∑ i, (f (RingOfIntegers.basis E i • x) : ℚ) • (integralBasis E).traceDual i

omit [IsCMField E] in
private lemma traceLift_eval (f : Module.Dual ℤ X) (x : X) (a : 𝓞 E) :
    Algebra.trace ℚ E (traceLift f x * algebraMap (𝓞 E) E a) = (f (a • x) : ℚ) := by
  classical
  let b := integralBasis E
  have hrepr (i : IntBasisIndex E) : b.traceDual.repr (traceLift f x) i =
      (f (RingOfIntegers.basis E i • x) : ℚ) := by simp [traceLift, b, Finsupp.single_apply, eq_comm]
  let lhs : 𝓞 E →ₗ[ℤ] ℚ := ((Algebra.trace ℚ E).restrictScalars ℤ).comp
    (((LinearMap.mul ℚ E (traceLift f x)).restrictScalars ℤ).comp (Algebra.linearMap (𝓞 E) E |>.restrictScalars ℤ))
  let rhs : 𝓞 E →ₗ[ℤ] ℚ := (Algebra.linearMap ℤ ℚ).comp (f.comp ((LinearMap.lsmul (𝓞 E) X |>.flip x).restrictScalars ℤ))
  have key : lhs = rhs := by
    refine (RingOfIntegers.basis E).ext fun i => ?_
    change Algebra.trace ℚ E (traceLift f x * algebraMap (𝓞 E) E (RingOfIntegers.basis E i)) = _
    rw [← integralBasis_apply, ← Algebra.traceForm_apply, ← b.traceDual_repr_apply]
    exact hrepr i
  exact LinearMap.congr_fun key a

omit [IsCMField E] in
private lemma traceLift_smul (f : Module.Dual ℤ X) (a : 𝓞 E) (x : X) :
    traceLift f (a • x) = algebraMap (𝓞 E) E a * traceLift f x := by
  let b := integralBasis E
  apply b.traceDual.ext_elem
  intro i
  rw [b.traceDual_repr_apply, b.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, integralBasis_apply, traceLift_eval]
  rw [show (algebraMap (𝓞 E) E a * traceLift f x) * algebraMap (𝓞 E) E (RingOfIntegers.basis E i) =
      traceLift f x * algebraMap (𝓞 E) E (RingOfIntegers.basis E i * a) by rw [map_mul]; ring,
    traceLift_eval, mul_smul]

private def pairForm (f g : Module.Dual ℤ X) : LinearMap.BilinForm ℤ X :=
  f.smulRight g

private lemma pairForm_apply (f g : Module.Dual ℤ X) (x y : X) :
    pairForm f g x y = f x * g y := rfl

private def cmAverage (bar : 𝓞 E ≃+* 𝓞 E) (t : IntBasisIndex E → 𝓞 E) :
    LinearMap.BilinForm ℤ X →ₗ[ℤ] LinearMap.BilinForm ℤ X where
  toFun B := ∑ i, B.compl₁₂
    ((LinearMap.lsmul (𝓞 E) X (RingOfIntegers.basis E i)).restrictScalars ℤ)
    ((LinearMap.lsmul (𝓞 E) X (bar (t i))).restrictScalars ℤ)
  map_add' B B' := by ext x y; simp only [LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_add_distrib,
    LinearMap.compl₁₂_apply]
  map_smul' n B := by ext x y; simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.compl₁₂_apply, Finset.smul_sum]

omit [IsCMField E] in
private lemma cmAverage_apply (bar : 𝓞 E ≃+* 𝓞 E) (t : IntBasisIndex E → 𝓞 E)
    (B : LinearMap.BilinForm ℤ X) (x y : X) :
    cmAverage bar t B x y = ∑ i, B (RingOfIntegers.basis E i • x) (bar (t i) • y) := by
  simp only [cmAverage, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  rfl

private lemma avg_pair_trace (bar : 𝓞 E ≃+* 𝓞 E)
    (hbar : ∀ a, algebraMap (𝓞 E) E (bar a) = IsCMField.complexConj E (algebraMap (𝓞 E) E a))
    (d : ℤ) (t : IntBasisIndex E → 𝓞 E)
    (ht : ∀ i, algebraMap (𝓞 E) E (t i) = (d : E) * (integralBasis E).traceDual i)
    (f g : Module.Dual ℤ X) (x y : X) :
    (cmAverage bar t (pairForm f g) x y : ℚ) =
      (d : ℚ) * Algebra.trace ℚ E (traceLift f x * IsCMField.complexConj E (traceLift g y)) := by
  classical
  rw [cmAverage_apply]
  simp only [pairForm_apply, Int.cast_sum, Int.cast_mul, ← traceLift_eval g y, hbar, ht, map_mul, map_intCast]
  have hf : traceLift f x =
      ∑ i, (f (RingOfIntegers.basis E i • x) : ℚ) • (integralBasis E).traceDual i := rfl
  rw [hf, Finset.sum_mul, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let r : ℚ := f (RingOfIntegers.basis E i • x)
  change r * _ = (d : ℚ) * Algebra.trace ℚ E
    ((r • (integralBasis E).traceDual i) * IsCMField.complexConj E (traceLift g y))
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have htr : Algebra.trace ℚ E (traceLift g y * ((d : E) * IsCMField.complexConj E ((integralBasis E).traceDual i))) =
      (d : ℚ) * Algebra.trace ℚ E ((integralBasis E).traceDual i * IsCMField.complexConj E (traceLift g y)) := by
    rw [← trace_conj (traceLift g y * _)]
    simp only [map_mul, map_intCast, IsCMField.complexConj_apply_apply]
    rw [show IsCMField.complexConj E (traceLift g y) * ((d : E) * (integralBasis E).traceDual i) =
      d • ((integralBasis E).traceDual i * IsCMField.complexConj E (traceLift g y)) by rw [zsmul_eq_mul]; ring,
      map_zsmul, zsmul_eq_mul]
  rw [htr]
  ring

end Average

section
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]

omit [IsCMField E] in
private lemma avg_acts_by_scale (bar : 𝓞 E ≃+* 𝓞 E)
    (d : ℤ) (t : IntBasisIndex E → 𝓞 E)
    (ht : ∀ i, algebraMap (𝓞 E) E (t i) = (d : E) * (integralBasis E).traceDual i)
    (β : LinearMap.BilinForm ℤ X)
    (hβ : ∀ (a : 𝓞 E) x y, β (a • x) y = β x (bar a • y)) :
    cmAverage bar t β = d • β := by
  have hsum : ∑ i, RingOfIntegers.basis E i * t i = (d : 𝓞 E) := by
    apply RingOfIntegers.coe_injective
    simp only [map_sum, map_mul, ht, ← integralBasis_apply, map_intCast]
    simp_rw [mul_left_comm _ (d : E), ← Finset.mul_sum, sum_basis_mul_traceDual, mul_one]
  ext x y
  rw [cmAverage_apply]
  simp_rw [hβ, ← mul_smul, ← map_mul]
  rw [← map_sum, ← Finset.sum_smul, ← map_sum, hsum, map_intCast, Int.cast_smul_eq_zsmul,
    map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply]

end

section
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]

private lemma avg_rank_one (bar : 𝓞 E ≃+* 𝓞 E)
    (hbar : ∀ a, algebraMap (𝓞 E) E (bar a) = IsCMField.complexConj E (algebraMap (𝓞 E) E a))
    (d : ℤ) (t : IntBasisIndex E → 𝓞 E) (hd : 0 < d)
    (ht : ∀ i, algebraMap (𝓞 E) E (t i) = (d : E) * (integralBasis E).traceDual i)
    (f : Module.Dual ℤ X) (hf : f ≠ 0) :
    let B := cmAverage bar t (pairForm f f)
    (∀ x y, B x y = B y x) ∧
    (∀ (a : 𝓞 E) x y, B (a • x) y = B x (bar a • y)) ∧
    (∀ x, 0 ≤ B x x) ∧ B ≠ 0 := by
  let B := cmAverage bar t (pairForm f f)
  change (∀ x y, B x y = B y x) ∧
    (∀ (a : 𝓞 E) x y, B (a • x) y = B x (bar a • y)) ∧ (∀ x, 0 ≤ B x x) ∧ B ≠ 0
  have hB (x y : X) : (B x y : ℚ) = (d : ℚ) * Algebra.trace ℚ E
      (traceLift (E := E) f x * IsCMField.complexConj E (traceLift (E := E) f y)) := avg_pair_trace bar hbar d t ht f f x y
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hp (x : X) (hx : traceLift (E := E) f x ≠ 0) : 0 < B x x := by
    have hh : 0 < (B x x : ℚ) := by rw [hB]; exact mul_pos hdq (trace_conj_mul_pos hx)
    exact_mod_cast hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have hh : (B x y : ℚ) = (B y x : ℚ) := by
      rw [hB, hB, ← trace_conj (traceLift (E := E) f y * _)]
      simp only [map_mul, IsCMField.complexConj_apply_apply]
      rw [mul_comm (IsCMField.complexConj E (traceLift (E := E) f y))]
    exact_mod_cast hh
  · intro a x y
    have hh : (B (a • x) y : ℚ) = (B x (bar a • y) : ℚ) := by
      rw [hB, hB, traceLift_smul, traceLift_smul, hbar]
      simp only [map_mul, IsCMField.complexConj_apply_apply]
      congr 2
      ring
    exact_mod_cast hh
  · intro x
    by_cases hx : traceLift (E := E) f x = 0
    · have hh : (B x x : ℚ) = 0 := by simp [hB, hx]
      exact (show B x x = 0 by exact_mod_cast hh).ge
    · exact (hp x hx).le
  · intro hzero
    apply hf
    ext x
    have hx : traceLift (E := E) f x = 0 := by
      by_contra hn
      simpa [hzero] using hp x hn
    have h := traceLift_eval (E := E) f x 1
    simp [hx] at h
    change f x = 0
    exact_mod_cast h.symm

end

open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E)
    (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X]
    [Module.Projective (𝓞 E) X],
    ∀ ℓ m : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ,
      (∀ β : LinearMap.BilinForm ℤ X, (∀ x y, β x y = β y x) ∧
        (∀ (a : 𝓞 E) x y, β (a • x) y = β x (H.bar a • y)) →
        (∀ x, 0 ≤ β x x) → β ≠ 0 → 0 < ℓ β) →
      ∃ C : ℕ, ∀ β : LinearMap.BilinForm ℤ X,
        (∀ x y, β x y = β y x) ∧
          (∀ (a : 𝓞 E) x y, β (a • x) y = β x (H.bar a • y)) →
        (∀ x, 0 ≤ β x x) → m β ≤ C * ℓ β := by
  classical
  intro E _ _ _ H X _ _ _ _ ℓ m hℓ
  let : Module.Finite ℤ X := Module.Finite.trans (𝓞 E) X
  let : Module.IsTorsionFree ℤ X := Module.IsTorsionFree.trans (𝓞 E) (S := ℤ) (M := X)
  let b := Module.Free.chooseBasis ℤ X
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ X)
  obtain ⟨d, t, hd, ht⟩ := integral_trace_dual E
  let P : LinearMap.BilinForm ℤ X →ₗ[ℤ] LinearMap.BilinForm ℤ X := cmAverage H.bar t
  let L := ℓ.comp P
  let M := m.comp P
  have hL : ∀ f : Module.Dual ℤ X, f ≠ 0 → 0 < L (f.smulRight f) := by
    intro f hf
    obtain ⟨hsym, hbal, hnonneg, hne⟩ := avg_rank_one H.bar H.bar_eq d t hd ht f hf
    exact hℓ _ ⟨hsym, hbal⟩ hnonneg hne
  obtain ⟨C, hC⟩ := dominance_on_forms b L M hL
  refine ⟨C, fun β hβ hpos => ?_⟩
  have h := hC β hβ.1 hpos
  change m (P β) ≤ (C : ℤ) * ℓ (P β) at h
  have hscale : P β = d • β := avg_acts_by_scale H.bar d t ht β hβ.2
  rw [hscale, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h
  change d * m β ≤ (C : ℤ) * (d * ℓ β) at h
  rw [mul_left_comm (C : ℤ) d] at h
  exact le_of_mul_le_mul_left h hd
