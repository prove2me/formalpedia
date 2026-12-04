-- Prove2me | solution 1 for Formalism.L2.SG.Pf.DstarIdxPf.dstarIdx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:01.198941+00:00
-- url     : https://prove2.me/submissions/d3fc69bb-0fce-40a4-a8aa-0da237e38a52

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
import Theorems.hex_a6.hex_6d.Thm_Formalism_L2_SG_Pf_DstarIdxPf_ratio_eq
import Theorems.hex_00.hex_f4.Thm_Formalism_L2_SG_Pf_DstarIdxPf_lIdx_eq
import Theorems.hex_f2.hex_09.Thm_Formalism_L2_SG_Pf_DstarIdxPf_prod_typ
import Theorems.hex_74.hex_fa.Thm_Formalism_L2_SG_Closed_adelic_isomorphism_statement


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
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.DstarIdxPf
theorem _root_.solution (hR : ∀ p : TypX X, MassDataIdxSteps.StRed X p)
    (hI : ∀ (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (p : TypX X), MassDataIdxSteps.StImA X hb p) :
    Formalism.L2.SG.Pf.RowDictPf.DstarIdx X := by
  let hb := (Formalism.L2.SG.Closed.adelic_isomorphism_statement X.B.I).1
  unfold Formalism.L2.SG.Pf.RowDictPf.DstarIdx
  rw [ratio_eq X hb]
  rw [Finset.prod_congr rfl (fun p _ => lIdx_eq X hb p (hR p) (hI hb p))]
  rw [prod_typ X (fun g => Formalism.MainNotions.StandardLattice.idxRowLoc g D.R.k D.R.m)]
  rfl
end Formalism.L2.SG.Pf.DstarIdxPf
