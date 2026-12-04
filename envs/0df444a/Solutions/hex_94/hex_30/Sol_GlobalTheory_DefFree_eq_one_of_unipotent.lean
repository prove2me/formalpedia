-- Prove2me | solution 1 for GlobalTheory.DefFree.eq_one_of_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:08:35.522036+00:00
-- url     : https://prove2.me/submissions/c4dd1ff3-000a-4944-89bf-679900a968c2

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
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_DefFree_isNilpotent_sub_one_of_full_block_unipotent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_82.hex_bd.Thm_Formalism_L2_DIV_conjIn_apply
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_T_eq_one_of_finiteOrder_unipotentReduction_largePrime
import Theorems.hex_ea.hex_71.Thm_GlobalTheory_T_isOfFinOrder_of_conj_mem_selfDualLatticeStabilizer
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
namespace GlobalTheory.DefFree
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hU : IsDefUnimod D.sp.cm V.gram Λ) (hβ : IsFrame β Λ)
    (hr : L.r = V.rank) (PP : L.Pg) {p : ℕ} (hp : p.Prime) (hc : CharP (kP PP.1) p)
    (hbig : Module.finrank ℚ D.host.E * V.rank + 1 < p) (u : UR D.sp.cm V.gram) (x : UA D.sp.cm V.gram)
    (hu : conjIn D.sp.cm V.gram (x : GL (Fin V.rank) (EAf D)) u ∈ parLev D.sp.cm V.gram β L)
    (hn : IsNilpotent ((rTup β L (conjIn D.sp.cm V.gram (x : GL (Fin V.rank) (EAf D)) u) PP).val - 1)) : u = 1 := by
  have hfin := GlobalTheory.T.isOfFinOrder_of_conj_mem_selfDualLatticeStabilizer _ _ D.sp.cm _ _ Λ β hU hβ u x (parLev_St hu)
  obtain ⟨y, hy⟩ := parLev_St hu
  have hn' := isNilpotent_sub_one_of_full_block_unipotent L.hr hr (blockTri_blkOf_le _ _ (parLev_g hu PP.2)) hn
  rw [← hy, redFn_frGL] at hn'
  refine Subtype.ext (GlobalTheory.T.eq_one_of_finiteOrder_unipotentReduction_largePrime D.host.E (EAf D) (kP PP.1) _ (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) (resS D.host.F PP.1) p V.rank hp hc hbig u
    ((x : GL (Fin V.rank) (EAf D)) * β) y ((UR D.sp.cm V.gram).subtype.isOfFinOrder hfin) ?_ hn')
  rw [conjIn_apply] at hy
  have hy' : β * Formalism.UG.bc _ y * β⁻¹ = _ := hy
  rw [_root_.mul_inv_rev, show β⁻¹ * (x : GL (Fin V.rank) (EAf D))⁻¹ * Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) (u : GL (Fin V.rank) D.host.E) * ((x : GL (Fin V.rank) (EAf D)) * β) =
    β⁻¹ * ((x : GL (Fin V.rank) (EAf D))⁻¹ * Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) (u : GL (Fin V.rank) D.host.E) * x) * β by group, ← hy']
  group
end GlobalTheory.DefFree
