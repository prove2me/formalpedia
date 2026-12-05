-- Prove2me | solution 1 for GlobalTheory.SenMult.aeval_eq_zero_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:31.780608+00:00
-- url     : https://prove2.me/submissions/6c0be21f-c510-4a5f-98da-326c5fbb3aba

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {O F Q : Type} [CommRing O] [Field F] [Algebra O F] [AddCommGroup Q] [Module O Q]
theorem solution [Module.Free O Q] (hinj : Function.Injective (algebraMap O F))
    (f : Module.End O Q) (S : Multiset F) (h : DiagWith (f.baseChange F) S) (p : Polynomial O)
    (hp : ∀ s ∈ S, Polynomial.aeval s p = 0) : Polynomial.aeval f p = 0 := by
  obtain ⟨m, b, e, he, rfl⟩ := h
  have h1 : ∀ (p : Polynomial O) (s : Fin m),
      (Polynomial.aeval f p).baseChange F (b s) = Polynomial.aeval (e s) p • b s := by
    intro p s
    induction p using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul]
    | add p q hp hq => simp only [map_add, LinearMap.baseChange_add, LinearMap.add_apply, hp, hq, add_smul]
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, Polynomial.aeval_X,
        Polynomial.aeval_X, LinearMap.baseChange_mul, Module.End.mul_apply, he, map_smul, ih, smul_smul, mul_comm]
  have h2 : (Polynomial.aeval f p).baseChange F = 0 := b.ext fun s => by
    rw [h1, hp _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val s)), zero_smul, LinearMap.zero_apply]
  ext x
  have h3 : (1 : F) ⊗ₜ[O] (Polynomial.aeval f p x) = 0 := by
    rw [← LinearMap.baseChange_tmul, h2, LinearMap.zero_apply]
  have h4 := Module.Flat.rTensor_preserves_injective_linearMap (M := Q) (Algebra.linearMap O F) hinj
  have h5 : (1 : O) ⊗ₜ[O] (Polynomial.aeval f p x) = 0 := h4 (by simpa using h3)
  simpa using congrArg (TensorProduct.lid O Q) h5
