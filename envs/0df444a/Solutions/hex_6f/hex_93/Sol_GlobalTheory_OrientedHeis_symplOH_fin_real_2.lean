-- Prove2me | solution 2 for GlobalTheory.OrientedHeis.symplOH_fin_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T01:56:05.892539+00:00
-- url     : https://prove2.me/submissions/aa49f2c8-e05b-4786-b67e-043e7b9bb0e0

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

theorem trace_map_baseChange_aux {F E R R' : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
    (f : R →ₐ[F] R') (z : R ⊗[F] E) :
    f (Algebra.trace R (R ⊗[F] E) z) =
      Algebra.trace R' (R' ⊗[F] E) (Algebra.TensorProduct.map f (AlgHom.id F E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [trace_tmul_aux]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_cA_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    (f : AF D.host.F →ₐ[D.host.F] R) (z : AE D) :
    Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (cA D z) =
      Algebra.TensorProduct.map (AlgHom.id D.host.F R) D.sp.cm.sig
        (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [cA, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_hO_zero_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    (f : AF D.host.F →ₐ[D.host.F] R) (S T : HSp D) (x y : WO S T)
    (h : x.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0 ∨
      y.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0) :
    Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (hO S T x y) = 0 := by
  unfold hO
  simp only [map_sum, map_mul]
  rcases h with h | h
  · have hx : ∀ d a, Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (x d a) = 0 :=
      fun d a => by simpa using congrFun (congrFun h d) a
    simp [hx]
  · have hy : ∀ c b, Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (y c b) = 0 :=
      fun c b => by simpa using congrFun (congrFun h c) b
    simp [part_cA_aux, hy]

theorem part_symplO_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    [FiniteDimensional D.host.F D.host.E]
    (f : AF D.host.F →ₐ[D.host.F] R) (S T : HSp D) (x y : WO S T)
    (h : x.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0 ∨
      y.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0) :
    f (symplO S T x y) = 0 := by
  unfold symplO
  rw [trace_map_baseChange_aux, map_mul, part_hO_zero_aux D f S T x y h, mul_zero, map_zero]

theorem fst_symplO_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0) : fstA D.host.F (symplO S T x y) = 0 := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  exact part_symplO_aux D (fstA D.host.F) S T x y h

theorem snd_symplO_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : sndA D.host.F (symplO S T x y) = 0 := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  exact part_symplO_aux D (sndA D.host.F) S T x y h

theorem symplO_eq_zero_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h1 : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0)
    (h2 : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : symplO S T x y = 0 := by
  have a := fst_symplO_aux D S T x y h1
  have b := snd_symplO_aux D S T x y h2
  exact Prod.ext a b

theorem symplOH_eq_zero_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h1 : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0)
    (h2 : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : symplOH S T x y = 0 := by
  unfold symplOH; rw [symplO_eq_zero_aux D S T x y h1 h2, mul_zero]

theorem solution {u x : WO S T} (hu : u.map (infPart D) = 0) (hx : x.map (finPart D) = 0) :
    symplOH S T u x = 0 ∧ symplOH S T x u = 0 := by
  exact ⟨symplOH_eq_zero_aux D S T u x (Or.inl hu) (Or.inr hx), symplOH_eq_zero_aux D S T x u (Or.inr hu) (Or.inl hx)⟩

