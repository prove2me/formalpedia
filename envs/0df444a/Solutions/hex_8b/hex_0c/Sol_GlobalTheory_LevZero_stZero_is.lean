-- Prove2me | solution 1 for GlobalTheory.LevZero.stZero_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:08.736406+00:00
-- url     : https://prove2.me/submissions/47986db7-37f9-45b0-ae73-80b0a186877d

import Mathlib
import Definitions.hex_9a.hex_72.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedBy
import Definitions.hex_49.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainCommutationValid
import Definitions.hex_98.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStageYValid
import Definitions.hex_cc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTypePlacesOfLevCh
import Definitions.hex_9c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLocalTypeData
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_44.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_selfDual
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_bd.hex_83.Thm_GlobalTheory_BaseChain_stageY_is
import Theorems.hex_88.hex_96.Thm_GlobalTheory_ChainOnto_RelInh_stageY_is
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_6e.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Core.Mi ValuativeRel
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevZero
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}
set_option maxHeartbeats 1000000
namespace GlobalTheory.LevZero
theorem _root_.solution (W : RealPack ex) (hP : PkHyp W) (hm : 0 < D.R.m) : (stZero W).st.Is (GlobalTheory.BaseChain.com W) 0 := by
  have h := GlobalTheory.BaseChain.stageY_is W hP 0 hm
  exact ⟨h.rank, h.sigOK, h.sig, h.par, h.selfDual, h.frame, h.base, ⟨r_le_Y 0, fun _ => 1, rfl⟩, h.haar, h.fund⟩
end GlobalTheory.LevZero
