-- Prove2me | solution 1 for DiscreteGroups.T1.G.lg_one_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:53.198559+00:00
-- url     : https://prove2.me/submissions/9d875ffa-fcfb-4321-8875-387e945d6984

import Definitions.hex_1f.hex_ba.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ExistsBumpOne
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Definitions.hex_f0.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairD
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_44.hex_e3.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableShift
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution : lg (1 : GA E n) = 0 := by
  have h := lg_mul (1 : GA E n) 1
  rw [mul_one] at h
  linarith
end DiscreteGroups.T1.G
