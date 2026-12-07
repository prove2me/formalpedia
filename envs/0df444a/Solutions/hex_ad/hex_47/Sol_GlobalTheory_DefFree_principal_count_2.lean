-- Prove2me | solution 2 for GlobalTheory.DefFree.principal_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:35.932607+00:00
-- url     : https://prove2.me/submissions/78a0f201-d54f-4782-a869-68043b35e9b1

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
import Theorems.hex_80.hex_b4.Thm_GlobalTheory_DefFree_finrank_multilinear
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_53.Thm_GlobalTheory_DefFree_evAt_apply
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_T_exists_coefficientSpace_dual_discreteSeriesModel_posDef
import Theorems.hex_df.hex_f8.Thm_GlobalTheory_T_exists_multiplicityMap_prescribed_value_definite
import Theorems.hex_81.hex_d2.Thm_GlobalTheory_T_finrank_eq_card_mul_and_trace_eq_zero_of_free_values_alt
import Theorems.hex_5a.hex_15.Thm_GlobalTheory_T_realPoint_acts_linearly_on_multiplicity_values_posDef
import Theorems.hex_eb.hex_2c.Thm_GlobalTheory_T_unitaryGroup_adelicClasses_via_finiteAdelicPart
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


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
theorem _root_.solution {θ : InfFam D} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) {β : GL (Fin V.rank) (EAf D)}
    {L : LevDat D.host.E ℂ V.rank} (hθ : IsInfFam θ) (hs : V.SigOK) (hd : V.IsDefinite) (hM : AllPlus M)
    (hχ : ∀ x, levFn β (flag1L L) x = 1) [Finite (Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)))]
    (hΓ : ∀ c : Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)), Gam c = ⊥) :
    FiniteDimensional ℂ (Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L))) ∧
      Module.finrank ℂ (Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L))) =
        Nat.card (Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L))) * ∏ τ, Module.finrank ℂ (M.H τ) ∧
      ∀ (H : Type) [AddCommGroup H] [Module ℂ H] (e : H →ₗ[ℂ] MMap M), Function.Injective e →
        LinearMap.range e = Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) → ∀ (A : Module.End ℂ H) (κ : GA D V),
        (∀ x v h, e (A x) v h = e x v (h * κ)) →
        (∀ h, clsA V (lev D.sp.cm V.gram β (flag1L L)) (h * κ) ≠ clsA V (lev D.sp.cm V.gram β (flag1L L)) h) →
        LinearMap.trace ℂ H A = 0 := by
  have hfin := GlobalTheory.DefLift.AllPlus.finite_smooth_irreducible D V S M hM
  haveI : ∀ τ, FiniteDimensional ℂ (M.H τ) := fun τ => (hfin τ).1
  obtain ⟨c, pr, hc, hpr, hsurj⟩ := GlobalTheory.T.exists_coefficientSpace_dual_discreteSeriesModel_posDef D θ V S M hθ hM
  obtain ⟨a1, -, -, -, a5⟩ := GlobalTheory.T.unitaryGroup_adelicClasses_via_finiteAdelicPart D V
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.finrank_eq_card_mul_and_trace_eq_zero_of_free_values_alt (GA D V) _ (MMap M) _ (clsA V (lev D.sp.cm V.gram β (flag1L L))) (evAt M)
    (Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)))
    (fun c => by
      obtain ⟨h, -, e⟩ := a1 (rep c)
      exact ⟨h, by rw [clsA, e, mk_rep]⟩)
    (fun T hT => by
      ext v h
      exact congrArg (fun f => f v) (hT h))
    (fun h h' e => by
      obtain ⟨γ, hγ, κ, hκ, k, hk, rfl⟩ := (a5 _ h h').1 e
      obtain ⟨φ, hφ⟩ := GlobalTheory.T.realPoint_acts_linearly_on_multiplicity_values_posDef D θ V S M hθ hM k hk
      refine ⟨φ, fun T hT => ?_⟩
      rw [hφ _ _ T hT]
      congr 1
      ext v
      have hT' := (GlobalTheory.MultMem.mem_mult_iff D θ V S M _ _ T).1 hT
      rw [evAt_apply, evAt_apply, hT'.lev v κ hκ, (hT'.aut v).left γ hγ, levChi, hχ, Units.val_one, one_mul])
    (GlobalTheory.T.exists_multiplicityMap_prescribed_value_definite D θ V S M c pr β L hθ hs hd hc hpr hsurj hχ hΓ)
  refine ⟨h1, ?_, fun H _ _ e he hr A κ hA hκ => h3 H e he hr A (fun h => h * κ) (fun x h => ?_) hκ⟩
  · rw [h2, finrank_multilinear]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => by rw [(hfin τ).2.1, finrank_top]
  · ext v
    exact hA x v h
end GlobalTheory.DefFree
