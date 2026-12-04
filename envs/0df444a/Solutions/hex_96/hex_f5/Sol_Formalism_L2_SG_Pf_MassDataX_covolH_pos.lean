-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.covolH_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:19:53.19629+00:00
-- url     : https://prove2.me/submissions/084dcd54-ef76-47bc-bfd1-ea93b35ae84a

import Definitions.hex_6c.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXHaarPos
import Definitions.hex_0a.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRecPos
import Definitions.hex_90.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXVolH
import Definitions.hex_1b.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassHNonneg
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_95.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXColumns
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5a.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXCovolPos
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_1a.hex_e2.Thm_Formalism_L2_SG_Pf_MassDataX_classFinite_holds
import Theorems.hex_60.hex_6d.Thm_Formalism_L2_SG_Pf_MassDataX_hinfCompact_holds
import Theorems.hex_ef.hex_33.Thm_Formalism_L2_SG_Pf_MassDataX_kCompactOpen_holds
import Theorems.hex_e6.hex_48.Thm_Formalism_L2_SG_Pf_MassDataX_massH_pos
import Theorems.hex_eb.hex_9a.Thm_MassDataMassesW_massAll_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (w : D.what₂.Word) (hT : X.MeasTie hb) :
    0 < covol (X.measW w).μH := by
  have hM : massH X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) (frameOf X w) =
      covol (X.measW w).μH / ((X.muH w Set.univ).toReal *
        ((X.measW w).μHf (Subtype.val ⁻¹' (MassDataMassesW.KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)))).toReal) :=
    MassDataMassesW.massAll_of hinfCompact_holds kCompactOpen_holds classFinite_holds X hb w hT
  have hm := massH_pos X w
  rw [hM] at hm
  rcases div_pos_iff.mp hm with h | h
  · exact h.1
  · exact absurd h.2 (not_lt.mpr (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
end Formalism.L2.SG.Pf.MassDataX
