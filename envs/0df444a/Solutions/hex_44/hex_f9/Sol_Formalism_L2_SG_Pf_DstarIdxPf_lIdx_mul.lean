-- Prove2me | solution 1 for Formalism.L2.SG.Pf.DstarIdxPf.lIdx_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:01.960931+00:00
-- url     : https://prove2.me/submissions/270bbbe4-7d63-47a0-85eb-1d1e950d468e

import Mathlib
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_dc.hex_63.Thm_Formalism_L2_SG_Pf_MassDataX_stK_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_c6.hex_c5.Thm_MassDataIdxSteps_finite_GL
import Theorems.hex_05.hex_41.Thm_MassDataIdxSteps_redIdx
import Theorems.hex_d2.hex_56.Thm_MassDataIdxSteps_stK_holds
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DstarIdxPf
open MeasureTheory Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets PI.MassDataKppVolLemmas
open scoped ENNReal
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
namespace Formalism.L2.SG.Pf.DstarIdxPf
theorem _root_.solution (p : TypX X) (hR : MassDataIdxSteps.StRed X p) (hI : MassDataIdxSteps.StImA X hb p) :
    lIdx X hb p * (nnC D.R.rS D.R.k (gOf p) * ukC D.R.k (gOf p)) = ggC D.R.rS D.R.k (gOf p) := by
  obtain ⟨K, hKs, -, -, -⟩ := MassDataIdxSteps.stK_holds X p
  obtain ⟨ρ, hρ, hker⟩ := hR K hKs
  obtain ⟨A, hAs, hAk, hcard⟩ := hI K hKs ρ hρ hker
  have := MassDataIdxSteps.finite_GL X p
  have key := MassDataIdxSteps.redIdx K _ ρ hρ A hAk
  have hKv : KvS X p = K := by
    have e : (K : Set _) = Formalism.L2.SG.TypedSets.Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1 := hKs
    rw [KvS, ← e, Subgroup.closure_eq]
  have hKpp : KppvS X hb p = A.map K.subtype := by
    rw [KppvS]
    have e : Formalism.L2.SG.TypedSets.compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1 =
        ((A.map K.subtype : Subgroup (MassDataIdxSteps.HAp X p)) : Set (MassDataIdxSteps.HAp X p)) := by
      rw [Subgroup.coe_map]
      exact hAs.symm
    rw [e, Subgroup.closure_eq]
  have hidx : lIdx X hb p = A.index := by
    rw [lIdx, hKv, hKpp, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
  rw [hidx, ← hcard]
  exact key
end Formalism.L2.SG.Pf.DstarIdxPf
