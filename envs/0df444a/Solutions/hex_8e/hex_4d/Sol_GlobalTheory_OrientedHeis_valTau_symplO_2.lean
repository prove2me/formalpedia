-- Prove2me | solution 2 for GlobalTheory.OrientedHeis.valTau_symplO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:28:50.750812+00:00
-- url     : https://prove2.me/submissions/c0d03a4f-3a2c-4e28-89ab-84210f251fc3

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmooth
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_8e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormula
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.FockCompare
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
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
theorem solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) (x y : WO S T) :
    valTau θ τ (symplO S T x y) = formAt S T τ (piW θ T S x τ) (piW θ T S y τ) := by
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
  unfold formAt
  congr 2
  simp only [hO, map_mul, map_sum, hinc, hconj]
  rfl

