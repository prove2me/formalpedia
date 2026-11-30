-- Prove2me | solution 2 for GlobalTheory.OrientedChar.valTau_symplO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:29:54.355293+00:00
-- url     : https://prove2.me/submissions/6d07c4eb-ce2a-49a7-b224-a7ea883c7a37

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_8e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormula
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.OrientedChar
variable {D : D7}
theorem trace_one_tmul_aux {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (e : E) :
    Algebra.trace R (R ⊗[F] E) (1 ⊗ₜ e) = algebraMap F R (Algebra.trace F E e) := by
  classical
  let b := Module.Free.chooseBasis F E
  rw [Algebra.trace_eq_matrix_trace (Algebra.TensorProduct.basis R b), Algebra.trace_eq_matrix_trace b,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem trace_tmul_aux {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (r : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (r ⊗ₜ e) = r * algebraMap F R (Algebra.trace F E e) := by
  have : (r ⊗ₜ e : R ⊗[F] E) = r • (1 ⊗ₜ e) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, map_smul, trace_one_tmul_aux, smul_eq_mul]

theorem trace_cm_aux {K : Type} [Field K] [NumberField K] [IsCMField K] (e : K) :
    algebraMap (maximalRealSubfield K) K (Algebra.trace (maximalRealSubfield K) K e) =
      e + IsCMField.complexConj K e := by
  classical
  rw [trace_eq_sum_automorphisms]
  have hne : IsCMField.complexConj K ≠ 1 := IsCMField.complexConj_ne_one K
  have hcard : Nat.card (K ≃ₐ[maximalRealSubfield K] K) = 2 :=
    (IsCMField.isQuadraticExtension (K := K)).finrank_eq_two' ▸
      IsGalois.card_aut_eq_finrank (maximalRealSubfield K) K
  have huniv : (Finset.univ : Finset (K ≃ₐ[maximalRealSubfield K] K)) =
      {1, IsCMField.complexConj K} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, Finset.card_pair (Ne.symm hne)]
  rw [huniv, Finset.sum_pair (Ne.symm hne)]
  rfl

theorem alg_trace_aux (D : D7) (z : AE D) :
    algebraMap (AF D.host.F) (AE D) (Algebra.trace (AF D.host.F) (AE D) z) = z + cA D z := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e =>
    have hc : cA D (r ⊗ₜ e) = r ⊗ₜ IsCMField.complexConj D.host.E e := by
      simp [cA, sigR]; rfl
    rw [hc, trace_tmul_aux, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, trace_cm_aux,
      TensorProduct.tmul_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; abel

theorem real_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (a : Ainf D.host.F) :
    (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0 := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have hc := (hθ τ).2
  have hcl : IsClosed {a : Ainf D.host.F | (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp hc) continuous_const
  have hd := NumberField.InfiniteAdeleRing.denseRange_algebraMap D.host.F
  refine hd.induction_on (p := fun a => (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0) a hcl ?_
  intro c
  show (θ τ (algebraMap _ _ c ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, (hθ τ).1]
  have h1 : IsCMField.complexConj D.host.E (algebraMap D.host.F D.host.E c) = algebraMap D.host.F D.host.E c :=
    (IsCMField.complexConj_eq_self_iff D.host.E _).2 c.2
  have h2 := IsCMField.complexEmbedding_complexConj D.host.E (tauE D τ) (algebraMap D.host.F D.host.E c)
  rw [h1] at h2
  exact Complex.conj_eq_iff_im.1 h2.symm

theorem map_inv_aux {E : Type} [Field E] {n : Type} [Fintype n] [DecidableEq n] (f : E →+* ℂ)
    (A : Matrix n n E) : (A.map f)⁻¹ = A⁻¹.map f := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ h, Matrix.map_one _ (map_zero f) (map_one f)]
  · have h' : ¬ IsUnit (A.map f).det := by
      rw [show (A.map f).det = f A.det from (RingHom.map_det f A).symm, isUnit_iff_ne_zero, ne_eq, map_eq_zero, ← ne_eq, ← isUnit_iff_ne_zero]
      exact h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      Matrix.map_zero _ (map_zero f)]

theorem mul4_aux {m n : Type} [Fintype m] [Fintype n] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix m m ℂ) (X : Matrix m n ℂ) (a : n) :
    (A * B * C * X) a a = ∑ b, ∑ e, ∑ d, A a b * B b e * C e d * X d a := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
theorem solution {θ : InfFam D} (hθ : IsInfFam θ) (S T : HSp D) (τ : D.what₂.Tau) (x y : WO S T) :
    valTau θ τ (symplO S T x y) = omAt S T τ (piW θ T S x τ) (piW θ T S y τ) := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have hsplit : ∀ (b : Ainf D.host.F) (e : D.host.E), θ τ (b ⊗ₜ e) = θ τ (b ⊗ₜ 1) * tauE D τ e := by
    intro b e; rw [← (hθ τ).1, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hconj : ∀ z : AE D, θ τ (infPart D (cA D z)) = starRingEnd ℂ (θ τ (infPart D z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r e =>
      have hc : cA D (r ⊗ₜ e) = r ⊗ₜ IsCMField.complexConj D.host.E e := by simp [cA, sigR]; rfl
      rw [hc]
      simp only [infPart, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      rw [hsplit, hsplit (fstA D.host.F r) e, map_mul, IsCMField.complexEmbedding_complexConj]
      congr 1
      exact (Complex.conj_eq_iff_im.2 (real_aux D θ hθ τ _)).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinc : ∀ e, θ τ (infPart D (incA D e)) = tauE D τ e := by
    intro e
    show θ τ (infPart D (1 ⊗ₜ e)) = _
    simp only [infPart, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one]
    exact (hθ τ).1 e
  unfold valTau symplO
  rw [alg_trace_aux, map_add, map_add, hconj, Complex.add_re, Complex.conj_re, ← two_mul]
  unfold omAt
  congr 2
  simp only [hO, map_mul, map_sum, hinc, hconj, hAt, Matrix.trace, Matrix.diag, gramAt,
    map_inv_aux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [mul4_aux]
  simp only [Finset.mul_sum]
  rfl

