-- Prove2me | solution 2 for GlobalTheory.ConeEulerGen.finprod_ite_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:30:24.365982+00:00
-- url     : https://prove2.me/submissions/163a7c98-5594-40fb-958a-0c27a3fa3e85

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_65.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfComponents
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_21.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerNormalizedHaarRestricted
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProductStatement
import Definitions.hex_7f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicatorStatement
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Definitions.hex_80.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVacuumFixedByStabilizerStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerPeriodEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.ConeEulerGen
open GlobalTheory.TruncFix (truncU)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution {ι : Type} (S : Finset ι) (p q : ι → ℂ) (hq : ∀ᶠ v in cofinite, q v = 1) :
    ∏ᶠ v, (if v ∈ S then p v else q v) = (∏ v ∈ S, p v) * ∏ᶠ v, (if v ∈ S then 1 else q v) := by
  classical
  have hsplit : ∀ v, (if v ∈ S then p v else q v) = (if v ∈ S then p v else 1) * (if v ∈ S then 1 else q v) := by
    intro v; by_cases hv : v ∈ S <;> simp [hv]
  have hg : Function.HasFiniteMulSupport (fun v => if v ∈ S then p v else 1) := by
    apply S.finite_toSet.subset
    intro v hv
    by_contra h
    exact hv (by simp [show v ∉ S from h])
  have hh : Function.HasFiniteMulSupport (fun v => if v ∈ S then (1 : ℂ) else q v) := by
    have hfin : {v | ¬ q v = 1}.Finite := Filter.eventually_cofinite.mp hq
    apply hfin.subset
    intro v hv
    by_contra h
    apply hv
    simp only [Set.mem_setOf_eq, not_not] at h
    simp [h]
  rw [finprod_congr hsplit, finprod_mul_distrib hg hh]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · exact Finset.prod_congr rfl (fun v hv => by simp [hv])
  · intro v hv
    by_contra h
    exact hv (by simp [show v ∉ S from h])
