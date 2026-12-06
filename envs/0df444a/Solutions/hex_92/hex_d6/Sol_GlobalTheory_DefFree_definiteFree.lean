-- Prove2me | solution 1 for GlobalTheory.DefFree.definiteFree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:19:50.222581+00:00
-- url     : https://prove2.me/submissions/8151b173-f99a-459b-a6dc-1a9f641ba8f1

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPartStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointActsLinearlyOnMultiplicityValuesPosDefStatement
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPosStatement
import Definitions.hex_78.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefiniteStatement
import Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
import Definitions.hex_1d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOfFinOrderOfConjMemSelfDualLatticeStabilizerStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDefiniteSelfDualOfBaseFramePosDefStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeMonoidAlgebraOfCharacterVanishesOffOneStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishesStatement
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabelsStatement
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimesStatement
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGLStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProductStatement
import Definitions.hex_6a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQDStatement
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_DefFree_d0_eq
import Theorems.hex_59.hex_3e.Thm_GlobalTheory_DefFree_fixed_last
import Theorems.hex_25.hex_a1.Thm_GlobalTheory_DefFree_principal_last
import Theorems.hex_ea.hex_72.Thm_GlobalTheory_DefFree_unipAt_of_mem
import Theorems.hex_6b.hex_aa.Thm_GlobalTheory_GeoActRoad_levelLiftsExist_gridVertexSpaces
import Theorems.hex_79.hex_43.Thm_GlobalTheory_T_card_mul_finrank_subgroupEigenspace_of_trace_vanishes
import Theorems.hex_64.hex_f8.Thm_GlobalTheory_T_free_monoidAlgebra_of_character_vanishes_off_one
import Theorems.hex_8b.hex_ca.Thm_GlobalTheory_T_typePrime_large_and_one_mod_sixteen_q_d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
namespace GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Record
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem free_last (h : HidaSetting R F) (hbig : ∀ k, Module.finrank ℚ D.host.E * D.R.r + 1 < D.host.g k) {i : Fin D.R.m}
    (hi : (i : ℕ) + 1 = D.R.m) (b : Bool) : ActsFreely R F b i ∧ FreeCount R F b i := by
  obtain ⟨hP, hdim, htr⟩ := principal_last h hbig hi
  have htr' : ∀ g ∈ (F.lvl b).P, g ≠ 1 → LinearMap.trace ℂ _ (R.gW i (sg0 D A) g) = 0 :=
    fun g hg h1 => htr g h1 (unipAt_of_mem h b hg)
  have h0 : Nat.card (F.lvl b).P * d0 R F b i = dK R i := by
    rw [d0_eq h, ← hdim]
    exact GlobalTheory.T.card_mul_finrank_subgroupEigenspace_of_trace_vanishes G _ _ _ _ htr'
  refine ⟨⟨fun u hu => ?_, fun x κ hκ e => ?_⟩, ?_, h0, ?_⟩
  · obtain ⟨κ, -, h2, h3⟩ := GlobalTheory.GeoActRoad.levelLiftsExist_gridVertexSpaces h.lev i u
    have h3' : rTup (R.βW i) (R.datWp i (levB R F b)) (finE (Wc D i) κ) = u := h3
    exact ⟨finE (Wc D i) κ, ⟨h2, h3'.symm ▸ hu⟩, h3'⟩
  · refine fixed_last h hbig hi x κ hκ.1 ?_ e
    have h1 : R.eG.symm (rTup (R.βW i) (R.datWp i R.triv) (κ : GL (Fin (Wc D i).rank) (EAf D))) ∈ (F.lvl b).P := hκ.2
    have := unipAt_of_mem h b h1
    exact (R.eG.apply_symm_apply _).subst (motive := UnipAt R) this
  · rw [← hdim]
    exact GlobalTheory.T.free_monoidAlgebra_of_character_vanishes_off_one _ _ (repB R F b i) fun g hg => htr' g g.2 fun e => hg (Subtype.ext e)
  · have := hP.2.2.2.2.2.2.2
    rw [← h0] at this
    exact Nat.pos_of_mul_pos_left this
end Record
end GlobalTheory.DefFree
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution : DefiniteFree := by
  intro D L hP G _ _ Pl0 T A Ks _ _ _ R F h i hi
  have hbig := fun k => (GlobalTheory.T.typePrime_large_and_one_mod_sixteen_q_d D L hP k).1
  exact ⟨(principal_last h hbig hi).1, free_last h hbig hi⟩
