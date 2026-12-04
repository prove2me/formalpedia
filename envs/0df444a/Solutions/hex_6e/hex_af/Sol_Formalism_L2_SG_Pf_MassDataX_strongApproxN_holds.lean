-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.strongApproxN_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:30.781702+00:00
-- url     : https://prove2.me/submissions/bc83d003-504a-4c0c-a4fe-e424864dffb8

import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_b2.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NRatBridgeHolds
import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Definitions.hex_2f.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OpenCompact
import Definitions.hex_52.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MemSpanRIffSplit
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_9e.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDensePf
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_21.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSA
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_SG_Pf_MassDataX_nfinU_of_tf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_SG_Closed_AdBridgeIso_holds
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_b1.hex_ee.Thm_Formalism_L2_SG_Pf_SlabNDensePf_nilradical_strong_approximation
import Theorems.hex_f4.hex_a4.Thm_Formalism_L2_SG_Pf_kset_open
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_33.hex_22.Thm_MassDataMassesW_nRatBridge_holds
import Theorems.hex_22.hex_d1.Thm_MassDataMassesW_splitIso_holds
import Theorems.hex_76.hex_46.Thm_MassDataMassesW_split_toHA
import Theorems.hex_81.hex_d3.Thm_PIW_MassDataColumns_finHA_mem_Kf_iff
import Theorems.hex_9b.hex_20.Thm_PI_UnitaryGroupMassFormula_MeasWCore_mem_Nsub_iff
import Theorems.hex_18.hex_27.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splT_bijective
import Theorems.hex_8a.hex_9c.Thm_PI_WAU_kset_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets PI.MassDataKppVolLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution : MassDataMassesW.StrongApproxN := by
  intro D X u x hx
  have hb := Formalism.L2.SG.Closed.AdBridgeIso_holds X.B.I
  have : FiniteDimensional X.B.I.F X.B.I.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  obtain ⟨p, rfl⟩ := (toHA X.B.I hb).surjective x
  have hsp := MassDataMassesW.split_toHA X hb MassDataMassesW.splitIso_holds p
  have hxf := ((PI.UnitaryGroupMassFormula.MeasWCore.mem_Nsub_iff X.B.I.cm.sig X.B.I.J PI.UnitaryGroupMassFormula.MeasWCore.splT_bijective
    (frameOf X u) _).1 hx).2
  have hxf' : tf X.B.I hb p.2 ∈ Nsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) := by
    have e2 : haMap X.B.I.cm.sig X.B.I.J (sndA X.B.I.F) (toHA X.B.I hb p) = finHA X hb p.2 :=
      congrArg Prod.snd hsp
    rw [e2] at hxf
    exact hxf
  have hy : p.2 ∈ X.NfinU u := nfinU_of_tf X hb u p.2 hxf'
  have h1K : (1 : X.B.I.Gf) ∈ X.B.I.Kset :=
    (Formalism.L2.SG.Closed.level_subgroup_properties X).2.1 1 (Formalism.L2.SG.Closed.level_subgroup_is_group X).1
  have hUo : IsOpen {w : X.B.I.Gf | w⁻¹ * p.2 ∈ X.B.I.Kset} :=
    (Formalism.L2.SG.Pf.kset_open X.B.I).preimage (continuous_inv.mul continuous_const)
  have hyU : p.2 ∈ {w : X.B.I.Gf | w⁻¹ * p.2 ∈ X.B.I.Kset} := by
    show p.2⁻¹ * p.2 ∈ X.B.I.Kset
    rw [inv_mul_cancel]
    exact h1K
  obtain ⟨ν, hνGF, hν1, hν2, hνU⟩ := Formalism.L2.SG.Pf.SlabNDensePf.nilradical_strong_approximation D X u p.2 hy _ hUo hyU
  have hB := (MassDataMassesW.nRatBridge_holds X hb u ν).2 ⟨hνGF, hν1, hν2⟩
  refine ⟨(toHA X.B.I hb ν)⁻¹, Subgroup.inv_mem _ hB.1, Subgroup.inv_mem _ hB.2, ?_⟩
  rw [← map_inv, ← map_mul, MassDataMassesW.split_toHA X hb MassDataMassesW.splitIso_holds]
  exact (PIW.MassDataColumns.finHA_mem_Kf_iff X hb _).2 hνU
end Formalism.L2.SG.Pf.MassDataX
