-- Prove2me | solution 1 for GaussRepeaterNoGo.instrument_on_density_countable_ancilla
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:25:41.524691+00:00
-- url     : https://prove2.me/submissions/4cfbbc1b-8e22-4a65-b309-5a80a6baa957

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State IsTraceClassChannel tensorApply)

open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo.Amplification

private theorem realTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) : Hilbert J :=
  ⟨fun j => v (e j), (memℓp_gen_iff realTwo).mpr (((memℓp_gen_iff realTwo).mp v.property).comp_injective he)⟩

private theorem norm_restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) :
    ‖restrictVector e he v‖ ≤ ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum realTwo v]
  have hs := (memℓp_gen_iff realTwo).mp v.property
  exact (hs.comp_injective he).tsum_le_tsum_of_inj e he (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) hs

/-- A rectangular corner with injective row and column maps is trace class. -/
theorem traceClass_corner {I J : Type} {X : Matrix I I ℂ} (hX : IsTraceClass X)
    (e f : J → I) (he : Function.Injective e) (hf : Function.Injective f) : IsTraceClass (X.submatrix e f) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => restrictVector e he (R.left n), fun n => restrictVector f hf (R.right n), ?_, ?_⟩⟩
  · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ R.summable
    intro n
    exact mul_le_mul (norm_restrictVector e he (R.left n)) (norm_restrictVector f hf (R.right n))
      (norm_nonneg _) (norm_nonneg _)
  · intro i j
    exact R.coefficients (e i) (f j)

private theorem coefficients_abs_summable {I : Type} {X : Matrix I I ℂ} (R : NuclearExpansion X) (i j : I) :
    Summable (fun n => ‖R.left n i * star (R.right n j)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) R.summable
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (R.left n) i)
    (lp.norm_apply_le_norm (by norm_num) (R.right n) j) (norm_nonneg _) (norm_nonneg _)

theorem traceClass_scalar {I : Type} (c : ℂ) {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (c • X) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => c • R.left n, R.right, ?_, ?_⟩⟩
  · simpa only [norm_smul, mul_assoc] using R.summable.mul_left ‖c‖
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, R.coefficients, mul_assoc]
    rw [tsum_mul_left]

set_option maxHeartbeats 1400000 in
theorem traceClass_add {I : Type} {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X + Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let e := Equiv.natSumNatEquivNat
  refine ⟨⟨fun n => Sum.elim R.left S.left (e.symm n), fun n => Sum.elim R.right S.right (e.symm n), ?_, ?_⟩⟩
  · let a : ℕ ⊕ ℕ → ℝ := fun n => ‖Sum.elim R.left S.left n‖ * ‖Sum.elim R.right S.right n‖
    have ha : Summable a := Summable.sum a R.summable S.summable
    change Summable (a ∘ e.symm)
    exact (e.symm.summable_iff).mpr ha
  · intro i j
    rw [← e.tsum_eq]
    simp only [Equiv.symm_apply_apply, Matrix.add_apply, R.coefficients, S.coefficients]
    let a : ℕ ⊕ ℕ → ℂ := fun n => Sum.elim R.left S.left n i * star (Sum.elim R.right S.right n j)
    have hR : Summable (a ∘ Sum.inl) := (coefficients_abs_summable R i j).of_norm
    have hS : Summable (a ∘ Sum.inr) := (coefficients_abs_summable S i j).of_norm
    exact (Summable.tsum_sum hR hS).symm

theorem traceClass_zero {I : Type} : IsTraceClass (0 : Matrix I I ℂ) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_⟩⟩ <;> simp

theorem traceClass_single {I : Type} [DecidableEq I] (u v : I) (a : ℂ) :
    IsTraceClass (Matrix.single u v a) := by
  let b : Hilbert I := lp.single 2 u a
  let c : Hilbert I := lp.single 2 v 1
  refine ⟨⟨fun n => if n = 0 then b else 0, fun n => if n = 0 then c else 0, ?_, ?_⟩⟩
  · apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra! h0
    have hn0 : n ≠ 0 := by simpa using h0
    exact hn (by simp [hn0])
  · intro i j
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c]
      · simp [Matrix.single_apply, b, c, hj, Ne.symm hj]
    · by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c, hi, Ne.symm hi]
      · simp [Matrix.single_apply, b, c, hi, Ne.symm hi, hj, Ne.symm hj]

theorem traceClass_sum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (h : ∀ a ∈ s, IsTraceClass (M a)) : IsTraceClass (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (traceClass_zero (I := I))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact traceClass_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

set_option maxHeartbeats 1400000 in
private theorem tensorVector_summable {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    Summable (fun p : I × J => ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal) := by
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hU : Summable (fun i : I => ‖u i‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp u.property
  have hV : Summable (fun j : J => ‖v j‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp v.property
  exact hU.mul_of_nonneg hV
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

private def tensorVector {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) :=
  ⟨fun p => u p.1 * v p.2, (memℓp_gen_iff realTwo).mpr (tensorVector_summable u v)⟩

private theorem norm_tensorVector_le {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    ‖tensorVector u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ∑' p : I × J, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal ≤ (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum realTwo]
  have hU := (memℓp_gen_iff realTwo).mp u.property
  have hV := (memℓp_gen_iff realTwo).mp v.property
  apply le_of_eq
  symm
  apply tsum_mul_tsum_of_summable_norm
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hU
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hV

/-- The coefficientwise tensor product of two trace-class matrices is trace class. -/
theorem traceClass_tensor {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff X Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let appL (n : ℕ × ℕ) := tensorVector (R.left n.1) (S.left n.2)
  let appR (n : ℕ × ℕ) := tensorVector (R.right n.1) (S.right n.2)
  refine ⟨⟨appL ∘ Nat.pairEquiv.symm, appR ∘ Nat.pairEquiv.symm,?_,?_⟩⟩
  · let a (n : ℕ × ℕ) := ‖appL n‖ * ‖appR n‖
    change Summable (a ∘ Nat.pairEquiv.symm)
    apply Nat.pairEquiv.symm.summable_iff.mpr
    have h := R.summable.mul_of_nonneg S.summable (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) h
    change ‖appL n‖ * ‖appR n‖ ≤ (‖R.left n.1‖ * ‖R.right n.1‖) * (‖S.left n.2‖ * ‖S.right n.2‖)
    calc
      _ ≤ (‖R.left n.1‖ * ‖S.left n.2‖) * (‖R.right n.1‖ * ‖S.right n.2‖) :=
        mul_le_mul (norm_tensorVector_le _ _) (norm_tensorVector_le _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · intro i j
    rw [← Nat.pairEquiv.tsum_eq]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change X i.1 j.1 * Y i.2 j.2 = _
    rw [R.coefficients, S.coefficients, tsum_mul_tsum_of_summable_norm
      (coefficients_abs_summable R i.1 j.1) (coefficients_abs_summable S i.2 j.2)]
    apply tsum_congr
    intro n
    simp [appL, appR, tensorVector]
    ring

private theorem amplify_comp {I J K A : Type} (T : Matrix I I ℂ → Matrix J J ℂ)
    (V : Matrix J J ℂ → Matrix K K ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (V ∘ T) X = tensorApply V (tensorApply T X) := rfl

/-- The trace-class channel predicate is stable under composition. -/
theorem traceClassChannel_comp {I J K : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    {V : Matrix J J ℂ → Matrix K K ℂ} (hT : IsTraceClassChannel T) (hV : IsTraceClassChannel V) :
    IsTraceClassChannel (V ∘ T) := by
  refine ⟨fun X hX => hV.1 _ (hT.1 X hX), ?_, ?_, ?_⟩
  · intro X Y hx hy
    simp only [Function.comp_apply,hT.2.1 X Y hx hy,hV.2.1 _ _ (hT.1 _ hx) (hT.1 _ hy)]
  · intro c X hX
    simp only [Function.comp_apply,hT.2.2.1 c X hX,hV.2.2.1 c _ (hT.1 _ hX)]
  · intro n ρ
    rw [amplify_comp]
    exact hV.2.2.2 n ⟨_,hT.2.2.2 n ρ⟩

end GaussRepeaterNoGo.Amplification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo.Amplification

noncomputable def recoverChoiCorner {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  fun i j => ∑ u, ∑ v, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,i) (v,j)

/-- Finite input corners of a trace-class Choi operator produce trace-class outputs, even on an infinite basis. -/
theorem recoverChoiCorner_traceClass {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J) (X : Matrix A A ℂ) :
    IsTraceClass (recoverChoiCorner w J X) := by
  have he : recoverChoiCorner w J X =
      ∑ u : A, ∑ v : A, (((w u : ℂ) * (w v : ℂ))⁻¹ * X u v) •
        J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)) := by
    ext i j
    simp [recoverChoiCorner, Matrix.sum_apply]
  rw [he]
  apply traceClass_sum
  intro u hu
  apply traceClass_sum
  intro v hv
  apply traceClass_scalar
  exact traceClass_corner hJ _ _ (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)

private theorem recoverChoi_pos_aux {A B C D : Type} [Fintype A] [Fintype D] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) (l : D → B) (r : D → C) :
    Matrix.PosSemidef ((tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))) := by
  classical
  let Y : Matrix (A × D) (A × D) ℂ := fun a b => J (a.1,l a.2) (b.1,l b.2) * X (a.1,r a.2) (b.1,r b.2)
  have hY : Y.PosSemidef := by
    exact ((hJ.submatrix (fun a : A × D => (a.1,l a.2))).hadamard
      (hX.submatrix (fun a : A × D => (a.1,r a.2))))
  let P : Matrix D (A × D) ℂ := fun i a => if a.2 = i then (w a.1 : ℂ)⁻¹ else 0
  have hP := hY.mul_mul_conjTranspose_same P
  have hPY (i : D) (a : A × D) :
      (P * Y) i a = ∑ u : A, (w u : ℂ)⁻¹ * Y (u,i) a := by
    rw [Matrix.mul_apply]
    simp [P, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq']
  have hPt (a : A × D) (j : D) :
      Pᴴ a j = if a.2 = j then (w a.1 : ℂ)⁻¹ else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases h : a.2 = j <;> simp [P, h]
  let F : Matrix D D ℂ := (tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))
  change F.PosSemidef
  suffices he : F = P * Y * Pᴴ by rw [he]; exact hP
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hPY, hPt, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  dsimp [F, tensorApply, recoverChoiCorner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Y, _root_.mul_inv_rev]
  ring

/-- Complete positivity of finite-input weighted Choi reconstruction on arbitrary output and ancilla bases. -/
theorem recoverChoiCorner_cp {A B C : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) :
    (tensorApply (recoverChoiCorner w J) X).PosSemidef := by
  classical
  let T := tensorApply (recoverChoiCorner w J) X
  have hsub (s : Finset (B × C)) : (T.submatrix (Subtype.val : s → B × C) Subtype.val).PosSemidef :=
    recoverChoi_pos_aux w J hJ X hX (fun i : s => i.val.1) (fun i : s => i.val.2)
  change T.PosSemidef
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset (B × C) := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

end GaussRepeaterNoGo.Amplification


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.Amplification

private theorem diagonal_norm_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => ‖M i i‖) := by
  obtain ⟨R⟩ := hM
  let g : ℕ × I → ℝ := fun z => ‖R.left z.1 z.2‖ * ‖R.right z.1 z.2‖
  have h₂ : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hprod : Summable g := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun n => lp.summable_mul h₂ (R.left n) (R.right n),?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => lp.tsum_mul_le_mul_norm' h₂ (R.left n) (R.right n)) R.summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hprod.prod_symm.prod
  rw [R.coefficients]
  simpa only [g, Function.comp_apply, Prod.swap_prod_mk, norm_mul, norm_star] using
    (norm_tsum_le_tsum_norm (coefficients_abs_summable R i i))

theorem diagonal_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => M i i) := (diagonal_norm_summable hM).of_norm

/-- The exact weighted input marginal of a trace-class Choi corner implies trace preservation. -/
theorem recoverChoiCorner_preserves_trace {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0)
    (X : Matrix A A ℂ) : ∑' j : B, recoverChoiCorner w J X j j = ∑ u, X u u := by
  classical
  let Y (u v : A) (j : B) := ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,j) (v,j)
  have hs (u v : A) : Summable (Y u v) := (diagonal_summable
    (traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
      (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))).mul_left _
  have ht (u v : A) : ∑' j, Y u v j = if u = v then X u v else 0 := by
    dsimp [Y]
    rw [tsum_mul_left, htr]
    by_cases h : u = v
    · subst v
      have hw' : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
      have hn := mul_ne_zero hw' hw'
      rw [if_pos rfl, if_pos rfl, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    · simp [h]
  change (∑' j, ∑ u : A, ∑ v : A, Y u v j) = ∑ u, X u u
  have hS (u : A) (s : Finset A) : Summable (fun j => ∑ v ∈ s, Y u v j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact (hs u v).add ih
  rw [Summable.tsum_finsetSum (fun u _ => hS u Finset.univ)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Summable.tsum_finsetSum (fun v _ => hs u v)]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end GaussRepeaterNoGo.Amplification


namespace GaussRepeaterNoGo.Amplification

private theorem complexQuad_posSemidef {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (h : ∀ z, 0 ≤ star z ⬝ᵥ (M *ᵥ z)) : M.PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,h⟩
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have H : (inner ℂ v (M.toEuclideanLin v)).im = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply]
    rw [dotProduct_comm]
    exact (RCLike.nonneg_iff.mp (h v.ofLp)).2
  have hc := Complex.conj_eq_iff_im.mpr H
  rw [← inner_conj_symm (M.toEuclideanLin v) v]
  simpa using hc.symm

private theorem finsetQuad_submatrix {I : Type} (M : Matrix I I ℂ) (s : Finset I)
    (v : s → ℂ) (z : I → ℂ) (hz : ∀ i : s, z i = v i) :
    star v ⬝ᵥ (M.submatrix (Subtype.val : s → I) Subtype.val *ᵥ v) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j := by
  calc
    _ = ∑ i : s, ∑ j : s, star (z i) * M i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, hz, Finset.mul_sum, mul_assoc]
    _ = ∑ i : s, ∑ j ∈ s, star (z i) * M i j * z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_coe_sort s (fun j => star (z i) * M i j * z j)
    _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, star (z i) * M i j * z j)

theorem finite_quad_posSemidef {I : Type} {M : Matrix I I ℂ}
    (hM : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re) : M.PosSemidef := by
  classical
  have hsub (s : Finset I) : (M.submatrix (Subtype.val : s → I) Subtype.val).PosSemidef := by
    apply complexQuad_posSemidef
    intro v
    let z (i : I) := if h : i ∈ s then v ⟨i,h⟩ else 0
    rw [finsetQuad_submatrix M s v z (fun i => dif_pos i.property)]
    exact RCLike.nonneg_iff.mpr ⟨(hM s z).2,(hM s z).1⟩
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset I := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

theorem posSemidef_finite_quad {I : Type} {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re := by
  have h := (hM.submatrix (Subtype.val : s → I)).dotProduct_mulVec_nonneg (fun i : s => z i)
  rwa [finsetQuad_submatrix M s _ z (fun _ => rfl), RCLike.nonneg_iff, and_comm] at h

private theorem recoverChoiCorner_amplified_traceClass {A B C : Type} [Fintype A]
    (w : A → ℝ) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (X : Matrix (A × C) (A × C) ℂ) (hX : IsTraceClass X) :
    IsTraceClass (tensorApply (recoverChoiCorner w J) X) := by
  classical
  have hform : tensorApply (recoverChoiCorner w J) X =
      ∑ u : A, ∑ v : A, ((w u : ℂ) * (w v : ℂ))⁻¹ •
        QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff
          (J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)))
          (X.submatrix (fun i : C => (u,i)) (fun j : C => (v,j))) := by
    ext i j
    simp only [tensorApply, recoverChoiCorner, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hform]
  apply traceClass_sum
  intro u _
  apply traceClass_sum
  intro v _
  apply traceClass_scalar
  exact traceClass_tensor ((traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
    (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)))
      (traceClass_corner hX (fun i : C => (u,i)) (fun j : C => (v,j))
        (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))

end GaussRepeaterNoGo.Amplification

namespace GaussRepeaterNoGo.Amplification

private theorem trace_diag_fin_ancilla {B C : Type} [Fintype C] {M : Matrix (B × C) (B × C) ℂ}
    (hM : IsTraceClass M) : (∑' p : B × C, M p p) = ∑ c : C, ∑' b : B, M (b,c) (b,c) := by
  let e := Equiv.prodComm C B
  rw [← e.tsum_eq (fun p => M p p)]
  have hT : Summable (fun p : C × B => M (p.2,p.1) (p.2,p.1)) :=
    e.summable_iff.mpr (diagonal_summable hM)
  change (∑' p : C × B, M (p.2,p.1) (p.2,p.1)) = _
  rw [hT.tsum_prod, tsum_fintype]

theorem recoverChoiCorner_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ)
    (hJ : IsTraceClass J) (hJp : J.PosSemidef)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0) :
    IsTraceClassChannel (recoverChoiCorner w J) := by
  refine ⟨fun X _ => recoverChoiCorner_traceClass w J hJ X, ?_,?_,?_⟩
  · intro X Y hx hy
    ext a b
    simp [recoverChoiCorner, mul_add, add_mul, Finset.sum_add_distrib]
  · intro c X hx
    ext a b
    simp only [recoverChoiCorner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  · intro n ρ
    let X := ρ.coefficients
    let M := tensorApply (recoverChoiCorner w J) X
    have hX : IsDensity X := ρ.density
    have hM := recoverChoiCorner_amplified_traceClass w J hJ X hX.1
    have hMp : M.PosSemidef := recoverChoiCorner_cp w J hJp X (finite_quad_posSemidef hX.2.1)
    change IsDensity M
    refine ⟨hM, posSemidef_finite_quad hMp, Complex.reCLM.summable (diagonal_summable hM),?_⟩
    have hT : ∑' p, M p p = ∑' p, X p p := by
      rw [trace_diag_fin_ancilla hM, trace_diag_fin_ancilla hX.1]
      apply Finset.sum_congr rfl
      intro k hk
      exact (recoverChoiCorner_preserves_trace w hw J hJ htr (fun i j => X (i,k) (j,k))).trans
        (tsum_fintype _).symm
    change (∑' p, Complex.reCLM (M p p)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hM), hT,
      Complex.reCLM.map_tsum (diagonal_summable hX.1)]
    exact hX.2.2.2

end GaussRepeaterNoGo.Amplification


namespace GaussRepeaterNoGo.Amplification

private theorem traceClassChannel_map_sum {I J K : Type} (s : Finset K) (X : K → Matrix I I ℂ)
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (hX : ∀ k ∈ s, IsTraceClass (X k)) : T (∑ k ∈ s, X k) = ∑ k ∈ s, T (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using hT.2.2.1 (0 : ℂ) (0 : Matrix I I ℂ) traceClass_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hT.2.1 _ _ (hX a (Finset.mem_insert_self _ _))
        (traceClass_sum s X (fun k hk => hX k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk => hX k (Finset.mem_insert_of_mem hk))]

/-- A positive, nonzero diagonal weight does not lose any coefficients of a channel on a finite input basis. -/
theorem recoverChoiCorner_eq_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (T : Matrix A A ℂ → Matrix B B ℂ)
    (hT : IsTraceClassChannel T) (X : Matrix A A ℂ) :
    recoverChoiCorner w
      (fun a b => (w a.1 : ℂ) * (w b.1 : ℂ) * T (Matrix.single a.1 b.1 1) a.2 b.2) X = T X := by
  classical
  let U (u v : A) := Matrix.single u v (1 : ℂ)
  have hX : X = ∑ u : A, ∑ v : A, X u v • U u v := by
    ext i j
    have hs (u : A) : (∑ v, if i = u ∧ j = v then X u v else 0) = if i = u then X u j else 0 := by
      by_cases h : i = u <;> simp [h, Finset.sum_ite_eq]
    simp [U, Matrix.sum_apply, Matrix.single_apply, hs, Finset.sum_ite_eq, Eq.comm]
  have hS (u v : A) : IsTraceClass (X u v • U u v) := traceClass_scalar _ (traceClass_single _ _ _)
  have hX' : T X = ∑ u : A, ∑ v : A, X u v • T (U u v) := by
    conv_lhs => rw [hX]
    rw [traceClassChannel_map_sum _ _ hT (fun u _ => traceClass_sum _ _ (fun v _ => hS u v))]
    apply Finset.sum_congr rfl
    intro u _
    rw [traceClassChannel_map_sum _ _ hT (fun v _ => hS u v)]
    apply Finset.sum_congr rfl
    intro v _
    exact hT.2.2.1 _ _ (traceClass_single _ _ _)
  rw [hX']
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, recoverChoiCorner]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hu : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
  have hv : (w v : ℂ) ≠ 0 := by exact_mod_cast hw v
  dsimp [U]
  have h := inv_mul_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = (((w u : ℂ) * (w v : ℂ))⁻¹ * ((w u : ℂ) * (w v : ℂ))) *
        (X u v * T (Matrix.single u v 1) i j) := by ring
    _ = _ := by rw [h, one_mul]

end GaussRepeaterNoGo.Amplification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.Amplification

noncomputable def realTrace {I : Type} (M : Matrix I I ℂ) : ℝ := ∑' i, (M i i).re

lemma sum_reDiag {I : Type} {M : Matrix I I ℂ} (h : IsTraceClass M) :
    Summable fun i => (M i i).re := Complex.reCLM.summable (diagonal_summable h)

lemma posOp_diag_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) (i : I) : 0 ≤ (M i i).re :=
  (RCLike.nonneg_iff.mp (finite_quad_posSemidef h).diag_nonneg).1

lemma realTrace_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) : 0 ≤ realTrace M :=
  tsum_nonneg (posOp_diag_nonneg h)

lemma entry_sq_le_diag {I : Type} {M : Matrix I I ℂ} (hP : IsPosOp M) (i j : I) :
    ‖M i j‖^2 ≤ (M i i).re * (M j j).re := by
  classical
  let e : Fin 2 → I := ![i,j]
  have hd := ((finite_quad_posSemidef hP).submatrix e).det_nonneg
  have hij : M j i = star (M i j) := ((finite_quad_posSemidef hP).isHermitian.apply j i).symm
  have hii : M i i = ((M i i).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {i} (fun _ => 1)).1
  have hjj : M j j = ((M j j).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {j} (fun _ => 1)).1
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ M i i * M j j - M i j * M j i at hd
  rw [hij,hii,hjj,Complex.star_def,Complex.mul_conj, ← Complex.sq_norm,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hd
  exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp hd)
lemma entry_norm_le_realTrace {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) (i j : I) :
    ‖M i j‖ ≤ realTrace M := by
  have hsq := entry_sq_le_diag hP i j
  have hbound (k : I) : (M k k).re ≤ realTrace M := (sum_reDiag hM).le_tsum k (fun _ _ => posOp_diag_nonneg hP _)
  have hle : ‖M i j‖^2 ≤ (realTrace M)^2 := hsq.trans
    (by simpa [pow_two] using mul_le_mul (hbound i) (hbound j) (posOp_diag_nonneg hP j) (realTrace_nonneg hP))
  exact (sq_le_sq₀ (norm_nonneg _) (realTrace_nonneg hP)).mp hle

lemma posOp_add {I : Type} {M N : Matrix I I ℂ} (hM : IsPosOp M) (hN : IsPosOp N) : IsPosOp (M+N) :=
  posSemidef_finite_quad ((finite_quad_posSemidef hM).add (finite_quad_posSemidef hN))

lemma realTrace_add {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N) :
    realTrace (M+N) = realTrace M + realTrace N := by
  simp only [realTrace, Matrix.add_apply, Complex.add_re, (sum_reDiag hM).tsum_add (sum_reDiag hN)]

lemma realTrace_real_smul {I : Type} (r : ℝ) (M : Matrix I I ℂ) :
    realTrace ((r : ℂ) • M) = r * realTrace M := by
  simp only [realTrace, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, tsum_mul_left]

lemma realTrace_mono {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N)
    (hMN : IsPosOp (N - M)) : realTrace M ≤ realTrace N := by
  apply (sum_reDiag hM).tsum_le_tsum _ (sum_reDiag hN)
  intro i
  have := posOp_diag_nonneg hMN i
  simpa [sub_nonneg] using this

lemma zero_of_positive_trace_zero {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M)
    (hP : IsPosOp M) (h0 : realTrace M = 0) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.mp (by simpa [h0] using entry_norm_le_realTrace hM hP i j)

private def unitAncilla (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨_i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

lemma ae_instrument_positive {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} {M : Matrix I I ℂ} (hT : IsInstrument T)
    (hM : IsTraceClass M) (hP : IsPosOp M) : ∀ᵐ x, IsPosOp (T x M) := by
  let e := unitAncilla I
  let f := unitAncilla J
  let A := M.submatrix e e
  have hA := traceClass_corner hM e e e.injective e.injective
  have hAp : IsPosOp A := posSemidef_finite_quad ((finite_quad_posSemidef hP).submatrix e)
  filter_upwards [hT.completelyPositive 1 A hA hAp] with x hx
  exact posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix f.symm)

lemma posOp_real_smul {I : Type} (r : ℝ) (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : IsPosOp M) :
    IsPosOp ((r : ℂ) • M) := by
  intro s z
  have he : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((r : ℂ) • M) i j * z j) =
      (r : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,Complex.im_ofReal_mul,Complex.re_ofReal_mul,(hM s z).1,mul_zero]
  exact ⟨rfl, mul_nonneg hr (hM s z).2⟩

/-- A positive trace-class input has integrated output trace equal to its original trace. -/
theorem instrument_integrated_pos_trace {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) :
    (∫⁻ x, ENNReal.ofReal (realTrace (T x M))) = ENNReal.ofReal (realTrace M) := by
  let p := realTrace M
  rcases (realTrace_nonneg hP).eq_or_lt with hp | hp
  · have hM0 := zero_of_positive_trace_zero hM hP hp.symm
    have he := hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero
    rw [hM0]
    have hr : (fun x => ENNReal.ofReal (realTrace (T x 0))) =ᵐ[volume] 0 := by
      filter_upwards [he] with x hx
      have hxx : T x 0 = 0 := by simpa using hx
      simp [hxx,realTrace]
    rw [lintegral_congr_ae hr]
    simp [realTrace]
  · let X := ((p⁻¹ : ℝ) : ℂ) • M
    have hXtr := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
    have hXp : IsPosOp X := posOp_real_smul p⁻¹ (inv_nonneg.mpr hp.le) hP
    have hXd : IsDensity X := ⟨hXtr,hXp,sum_reDiag hXtr,by
      change realTrace X = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hp.ne']⟩
    have hMrep : (p : ℂ) • X = M := by
      dsimp [X]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rw [← hMrep]
    have hmeas : Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
      apply Measurable.ennreal_ofReal
      exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hXtr i i))
    have he : (fun x => ENNReal.ofReal (realTrace (T x ((p : ℂ) • X)))) =ᵐ[volume]
        fun x => ENNReal.ofReal p * ENNReal.ofReal (realTrace (T x X)) := by
      filter_upwards [hT.map_smul (p : ℂ) X hXtr] with x hx
      rw [hx, realTrace_real_smul, ENNReal.ofReal_mul hp.le]
    have hN : (∫⁻ x, ENNReal.ofReal (realTrace (T x X))) = 1 := hT.normalized X hXd
    rw [lintegral_congr_ae he, lintegral_const_mul _ hmeas, hN, mul_one, hMrep]

end GaussRepeaterNoGo.Amplification

open QAlgorithms.RealRegisters (Hilbert)
namespace GaussRepeaterNoGo.Amplification
private noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)


end GaussRepeaterNoGo.Amplification

open Matrix Filter
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)

namespace GaussRepeaterNoGo.Amplification

private theorem lpTwo_real_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem sqrt_diag_sq {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M) (i : I) :
    (Real.sqrt ((M i i).re))^2 = (M i i).re := Real.sq_sqrt (posOp_diag_nonneg hp i)

private noncomputable def sqrtDiagVector {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I := by
  refine ⟨fun i => ((Real.sqrt (M i i).re : ℝ) : ℂ), (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_ofNat, Real.rpow_two, sqrt_diag_sq hp] using hs

private theorem diagVector_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) :
    ‖M i j‖ ≤ ‖sqrtDiagVector hp hs i‖ * ‖sqrtDiagVector hp hs j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖M i j‖^2 ≤ ‖(Real.sqrt (M i i).re : ℂ)‖^2 * ‖(Real.sqrt (M j j).re : ℂ)‖^2
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),sqrt_diag_sq hp] using entry_sq_le_diag hp i j

private theorem lpTwo_holder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two

private theorem psdRow_summable {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    Summable fun j => ‖M i j * u j‖ := by
  let w := sqrtDiagVector hp hs
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ((lp.summable_mul lpTwo_holder w u).mul_left ‖w i‖)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _)

private theorem psdRow_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    ‖∑' j, M i j * u j‖ ≤ ‖sqrtDiagVector hp hs i‖ * (‖sqrtDiagVector hp hs‖ * ‖u‖) := by
  let w := sqrtDiagVector hp hs
  refine (norm_tsum_le_tsum_norm (psdRow_summable hp hs u i)).trans ?_
  calc
    _ ≤ ∑' j, ‖w i‖ * (‖w j‖ * ‖u j‖) := (psdRow_summable hp hs u i).tsum_le_tsum
      (fun j => by rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _))
      ((lp.summable_mul lpTwo_holder w u).mul_left _)
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' lpTwo_holder w u) (norm_nonneg _)

private noncomputable def psdKernelApply {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) : Hilbert I := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  refine ⟨fun i => ∑' j, M i j * u j, (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  have hsum := (memℓp_gen_iff lpTwo_real_pos).mp w.property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hsum.mul_right (b^2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private theorem psdKernelApply_norm {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) :
    ‖psdKernelApply hp hs u‖ ≤ ‖sqrtDiagVector hp hs‖ ^ 2 * ‖u‖ := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [pow_two,mul_assoc]
  change ‖psdKernelApply hp hs u‖ ≤ ‖w‖ * b
  apply lp.norm_le_of_tsum_le lpTwo_real_pos (mul_nonneg (norm_nonneg _) hb)
  rw [Real.mul_rpow (norm_nonneg _) hb, lp.norm_rpow_eq_tsum lpTwo_real_pos w, ← tsum_mul_right]
  have h1 := (memℓp_gen_iff lpTwo_real_pos).mp (psdKernelApply hp hs u).property
  have h2 := ((memℓp_gen_iff lpTwo_real_pos).mp w.property).mul_right (b ^ (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h1 h2 ⊢
  refine h1.tsum_le_tsum (fun i => ?_) h2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private noncomputable def psdKernelOperator {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I →L[ℂ] Hilbert I :=
  (show Hilbert I →ₗ[ℂ] Hilbert I from {
    toFun := psdKernelApply hp hs
    map_add' := by
      intro u v
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (u j + v j)) = (∑' j, M i j * u j) + ∑' j, M i j * v j
      simp_rw [mul_add]
      exact (psdRow_summable hp hs u i).of_norm.tsum_add (psdRow_summable hp hs v i).of_norm
    map_smul' := by
      intro c u
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (c * u j)) = c * ∑' j, M i j * u j
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring }).mkContinuous _ (psdKernelApply_norm hp hs)

private theorem psdKernelOperator_basis {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) : psdKernelOperator hp hs (numberBasis I j) i = M i j := by
  classical
  change (∑' k, M i k * (numberBasis I j) k) = _
  have h (k : I) : (numberBasis I j) k = if k = j then 1 else 0 := by
    rw [← (numberBasis I).repr_symm_single j]
    change lp.single (E := fun _ : I => ℂ) 2 j (1 : ℂ) k = _
    simp [lp.single_apply,Pi.single_apply]
  rw [tsum_eq_single j]
  · simp [h]
  · intro k hk
    simp [h,hk]

private theorem psdKernelOperator_positive {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : (psdKernelOperator hp hs).IsPositive := by
  classical
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hEntry (i j : I) : inner ℂ (b i) (A (b j)) = M i j := by
    rw [← b.repr_symm_single i]
    change inner ℂ (lp.single (E := fun _ : I => ℂ) 2 i 1) (A (b j)) = _
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    exact psdKernelOperator_basis hp hs i j
  have hnonneg (u : Hilbert I) : 0 ≤ inner ℂ u (A u) := by
    let S := {z : ℂ | 0 ≤ z}
    have hclosed : IsClosed S := by
      change IsClosed {z : ℂ | 0 ≤ z}
      have he : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z
        change 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0
        exact RCLike.nonneg_iff
      rw [he]
      exact (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
    have ht := b.hasSum_repr u
    apply hclosed.mem_of_tendsto ((by fun_prop : Continuous fun y : Hilbert I => inner ℂ y (A y)).continuousAt.tendsto.comp ht)
    apply Filter.Eventually.of_forall
    intro s
    change 0 ≤ inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i))
    have he : inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i)) =
        ∑ i ∈ s, ∑ j ∈ s, star (b.repr u i) * M i j * b.repr u j := by
      rw [map_sum,sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,inner_smul_left,inner_smul_right,hEntry]
      change star (b.repr u i) * (b.repr u j * M i j) = _
      ring
    rw [he]
    exact RCLike.nonneg_iff.mpr ⟨(hp s (b.repr u)).2,(hp s (b.repr u)).1⟩
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff A).mp
  apply (LinearMap.isPositive_iff_complex A.toLinearMap).mpr
  intro u
  have h := hnonneg u
  have he : star (inner ℂ u (A u)) = inner ℂ (A u) u := inner_conj_symm _ _
  obtain ⟨h₁',h₂'⟩ := RCLike.nonneg_iff.mp h
  have h' : 0 ≤ inner ℂ (A u) u := by
    rw [← he]
    apply RCLike.nonneg_iff.mpr
    refine ⟨h₁',?_⟩
    change (star (inner ℂ u (A u))).im = 0
    rw [Complex.star_def, Complex.conj_im]
    exact neg_eq_zero.mpr h₂'
  obtain ⟨h₁,h₂⟩ := RCLike.nonneg_iff.mp h'
  exact ⟨Complex.ext rfl h₂.symm,h₁⟩

private theorem positive_operator_square_root {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.IsPositive) :
    ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ B * B = A := by
  obtain ⟨B,hB,_,hBB⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isSelfAdjoint hA.spectrumRestricts
  exact ⟨B,hB,hBB⟩

set_option maxHeartbeats 350000 in
/-- A positive number-basis kernel with finite diagonal mass is nuclear. The positive
square root of its bounded operator gives a summable rank-one expansion. -/
theorem traceClass_of_positive_summable_diag {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) : IsTraceClass M := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hA : A.IsPositive := psdKernelOperator_positive hp hs
  obtain ⟨B,hB,hBB⟩ := positive_operator_square_root A hA
  have hBs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB

  have hcoord (x : Hilbert I) (i : I) : inner ℂ (b i) x = x i := (b.repr_apply_apply x i).symm
  let v (i : I) := B (b i)
  have hsymm (x y : Hilbert I) : inner ℂ (B x) y = inner ℂ x (B y) := hBs x y
  have hG (i j : I) : inner ℂ (v i) (v j) = M i j := calc
    _ = inner ℂ (b i) (B (B (b j))) := hsymm (b i) (B (b j))
    _ = inner ℂ (b i) (A (b j)) := congrArg (fun Q : Hilbert I →L[ℂ] Hilbert I =>
      inner ℂ (b i) (Q (b j))) hBB
    _ = A (b j) i := hcoord _ _
    _ = _ := psdKernelOperator_basis hp hs i j
  have hG' (i j : I) : HasSum (fun k => v k i * star (v k j)) (M i j) := by
    rw [← hG]
    refine (b.hasSum_inner_mul_inner (v i) (v j)).congr_fun fun k => ?_
    have h₁ : inner ℂ (v i) (b k) = v k i :=
      (hsymm (b i) (b k)).trans (hcoord _ _)
    have h₂ : inner ℂ (b k) (v j) = star (v k j) :=
      ((hsymm (b k) (b j)).symm.trans (inner_conj_symm _ _).symm).trans
        (congrArg star (hcoord _ _))
    exact (congrArg₂ (· * ·) h₁ h₂).symm
  have hv (i : I) : ‖v i‖ * ‖v i‖ = (M i i).re := by
    have hi : inner ℂ (v i) (v i) = ((‖v i‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    have he := congrArg Complex.re (hi.symm.trans (hG i i))
    simpa only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using he
  let f : ℕ → Hilbert I := Function.extend Encodable.encode v 0
  have hf (i : I) : f (Encodable.encode i) = v i := Function.Injective.extend_apply Encodable.encode_injective _ _ _
  have hzero (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hsum : Summable (fun k => ‖f k‖ * ‖f k‖) := by
    have he (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : ‖f k‖ * ‖f k‖ = 0 := by
      rw [hzero k hk,norm_zero,zero_mul]
    apply (Encodable.encode_injective.summable_iff he).mp
    refine hs.congr fun i => ?_
    change (M i i).re = ‖f (Encodable.encode i)‖ * ‖f (Encodable.encode i)‖
    exact (hv i).symm.trans (congrArg (fun u : Hilbert I => ‖u‖ * ‖u‖) (hf i).symm)
  refine ⟨⟨f,f,hsum,fun i j => ?_⟩⟩
  have hzero' (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k i * star (f k j) = 0 := by
    simp [hzero k hk]
  have hsum' : HasSum (fun k => f k i * star (f k j)) (M i j) := by
    apply (Encodable.encode_injective.hasSum_iff hzero').mp
    refine (hG' i j).congr_fun fun k => ?_
    change f (Encodable.encode k) i * star (f (Encodable.encode k) j) = v k i * star (v k j)
    exact congrArg (fun u : Hilbert I => u i * star (u j)) (hf k)
  exact hsum'.tsum_eq.symm

end GaussRepeaterNoGo.Amplification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply)

namespace GaussRepeaterNoGo.Amplification

private theorem ae_tensor_apply_positive {Ω I J A : Type} [MeasureSpace Ω] [Countable J]
    [Countable A] {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    ∀ᵐ x, IsPosOp (tensorApply (T x) X) := by
  classical
  have hf (s : Finset (J × A)) :
      ∀ᵐ x, ((tensorApply (T x) X).submatrix (Subtype.val : s → J × A) Subtype.val).PosSemidef := by
    let t : Finset A := s.image Prod.snd
    let B := {a // a ∈ t}
    let q := Fintype.equivFin B
    let e : I × Fin (Fintype.card B) → I × A := fun p => (p.1,(q.symm p.2).val)
    have he : Function.Injective e := by
      intro a b h
      exact Prod.ext (congrArg (Prod.fst : I × A → I) h)
        (q.symm.injective (Subtype.ext (congrArg (Prod.snd : I × A → A) h)))
    let Z := X.submatrix e e
    have hZ := traceClass_corner hX e e he he
    have hZp := posSemidef_finite_quad ((finite_quad_posSemidef hp).submatrix e)
    let δ (p : s) : J × Fin (Fintype.card B) :=
      (p.1.1,q ⟨p.1.2,Finset.mem_image_of_mem Prod.snd p.2⟩)
    filter_upwards [hT.completelyPositive _ Z hZ hZp] with x hx
    have hc : (tensorApply (T x) Z).submatrix δ δ =
        (tensorApply (T x) X).submatrix Subtype.val Subtype.val := by
      ext i j
      have heq (u : I) (p : s) : e (u,(δ p).2) = (u,p.1.2) := by simp [e,δ]
      change T x (fun u v => X (e (u,(δ i).2)) (e (v,(δ j).2))) i.val.1 j.val.1 =
        T x (fun u v => X (u,i.val.2) (v,j.val.2)) i.val.1 j.val.1
      simp_rw [heq]
    exact hc ▸ (finite_quad_posSemidef hx).submatrix δ
  filter_upwards [ae_all_iff.mpr hf] with x hx
  intro s z
  let Y := tensorApply (T x) X
  have hquad := (hx s).dotProduct_mulVec_nonneg (fun i : s => z i.val)
  change 0 ≤ ∑ i : s, star (z i.val) *
    (((Y.submatrix Subtype.val Subtype.val) *ᵥ (fun j : s => z j.val)) i) at hquad
  have heq : (∑ i : s, star (z i.val) *
      (((Y.submatrix Subtype.val Subtype.val) *ᵥ (fun j : s => z j.val)) i)) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * Y i j * z j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Finset.mul_sum, mul_assoc]
    calc
      _ = ∑ i : s, ∑ j ∈ s, star (z i.val) * (Y i.val j * z j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_coe_sort s (fun j => star (z i.val) * (Y i.val j * z j)))
      _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, star (z i) * (Y i j * z j))
  rw [heq] at hquad
  exact ⟨(RCLike.nonneg_iff.mp hquad).2,(RCLike.nonneg_iff.mp hquad).1⟩

/-- Applying an instrument to half of a joint density with a countable reference gives
positive trace-class output almost everywhere, and its integrated trace equals one. -/
theorem instrument_on_density_countable_ancilla {Ω I J A : Type} [MeasureSpace Ω]
    [Countable J] [Countable A] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) (ρ : State (I × A)) :
    (∀ᵐ x, IsTraceClass (tensorApply (T x) ρ.coefficients) ∧
      IsPosOp (tensorApply (T x) ρ.coefficients)) ∧
    (∫⁻ x, ENNReal.ofReal (realTrace (tensorApply (T x) ρ.coefficients))) = 1 := by
  classical
  let X := ρ.coefficients
  let Y (x : Ω) := tensorApply (T x) X
  let S (a : A) := X.submatrix (fun i => (i,a)) (fun j => (j,a))
  have hs (a : A) : IsTraceClass (S a) :=
    traceClass_corner ρ.density.1 _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  have hp (a : A) : IsPosOp (S a) :=
    posSemidef_finite_quad ((finite_quad_posSemidef ρ.density.2.1).submatrix _)
  let y (x : Ω) (p : J × A) := ENNReal.ofReal (Y x p p).re
  let f (x : Ω) := ∑' p, y x p
  have hmeas (p : J × A) : Measurable (fun x => y x p) :=
    (Complex.continuous_re.measurable.comp (hT.measurable _ (hs p.2) p.1 p.1)).ennreal_ofReal
  have hF : Measurable f := Measurable.tsum hmeas
  have hYpos := ae_tensor_apply_positive hT ρ.density.1 ρ.density.2.1
  have hae (a : A) : ∀ᵐ x, (∑' j : J, y x (j,a)) = ENNReal.ofReal (realTrace (T x (S a))) := by
    filter_upwards [hT.traceClass _ (hs a), ae_instrument_positive hT (hs a) (hp a)] with x ht hx
    exact (ENNReal.ofReal_tsum_of_nonneg (posOp_diag_nonneg hx) (sum_reDiag ht)).symm
  have hint : (∫⁻ x, f x) = 1 := by
    have hreindex (x : Ω) : f x = ∑' a : A, ∑' j : J, y x (j,a) := by
      change (∑' p, y x p) = _
      rw [← (Equiv.prodComm A J).tsum_eq (y x), ENNReal.tsum_prod']
      rfl
    simp_rw [hreindex]
    rw [lintegral_tsum (fun a => (Measurable.tsum fun j => hmeas (j,a)).aemeasurable)]
    have he (a : A) : (∫⁻ x, ∑' j : J, y x (j,a)) = ENNReal.ofReal (realTrace (S a)) :=
      (lintegral_congr_ae (hae a)).trans (instrument_integrated_pos_trace hT (hs a) (hp a))
    simp_rw [he]
    have hS (a : A) : ENNReal.ofReal (realTrace (S a)) = ∑' i : I, ENNReal.ofReal (X (i,a) (i,a)).re :=
      ENNReal.ofReal_tsum_of_nonneg (posOp_diag_nonneg (hp a)) (sum_reDiag (hs a))
    simp_rw [hS]
    rw [← ENNReal.tsum_prod' (f := fun p : A × I => ENNReal.ofReal (X (p.2,p.1) (p.2,p.1)).re)]
    change (∑' p, ENNReal.ofReal (X ((Equiv.prodComm A I) p) ((Equiv.prodComm A I) p)).re) = 1
    rw [(Equiv.prodComm A I).tsum_eq (fun p => ENNReal.ofReal (X p p).re)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (posOp_diag_nonneg ρ.density.2.1) ρ.density.2.2.1, ρ.density.2.2.2, ENNReal.ofReal_one]
  have hfin : ∀ᵐ x, f x < ∞ := ae_lt_top hF (by rw [hint]; exact ENNReal.one_ne_top)
  have hgood : ∀ᵐ x, IsPosOp (Y x) ∧ Summable (fun p : J × A => (Y x p p).re) := by
    filter_upwards [hYpos,hfin] with x hx ht
    exact ⟨hx, (ENNReal.summable_toReal ht.ne).congr (fun p =>
      ENNReal.toReal_ofReal (posOp_diag_nonneg hx p))⟩
  refine ⟨?_,(lintegral_congr_ae ?_).trans hint⟩
  · filter_upwards [hgood] with x hx
    exact ⟨traceClass_of_positive_summable_diag hx.1 hx.2,hx.1⟩
  · filter_upwards [hgood] with x hx
    exact ENNReal.ofReal_tsum_of_nonneg (posOp_diag_nonneg hx.1) hx.2

end GaussRepeaterNoGo.Amplification

namespace GaussRepeaterNoGo

theorem _root_.solution {Ω I J A : Type} [MeasureSpace Ω]
    [Countable J] [Countable A] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) (ρ : State (I × A)) :
    (∀ᵐ x, IsTraceClass (tensorApply (T x) ρ.coefficients) ∧
      IsPosOp (tensorApply (T x) ρ.coefficients)) ∧
    (∫⁻ x, ENNReal.ofReal (∑' p : J × A, (tensorApply (T x) ρ.coefficients p p).re)) = 1 := by
  exact Amplification.instrument_on_density_countable_ancilla hT ρ

end GaussRepeaterNoGo
