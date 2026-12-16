-- Prove2me | solution 1 for GlobalTheory.LevZero.bot_of_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:31.827647+00:00
-- url     : https://prove2.me/submissions/b9ed696a-3a80-40c2-b5cc-74be96086476

import Mathlib
import Definitions.hex_9a.hex_72.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedBy
import Definitions.hex_49.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainCommutationValid
import Definitions.hex_98.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStageYValid
import Definitions.hex_cc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTypePlacesOfLevCh
import Definitions.hex_9c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLocalTypeData
import Theorems.hex_e6.hex_b0.Thm_GlobalTheory_LevZero_pg_isTypePlaces
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_LevZero_stZero_is
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_ba.Thm_GlobalTheory_BaseChain_com_is
import Theorems.hex_21.hex_33.Thm_GlobalTheory_ChainOnto_RelInh_com_is
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution (W : RealPack ex) (hP : PkHyp W) (hm : 0 < D.R.m) {u : D.what₂.Word} (f : FamCh W u) (v : VCom f.c) (hv : v.Is)
    (ht : VTie f v) {n : ℕ} (G : (pk W).Pg → GLoc v) (pl : Fin n ≃ (pk W).Pg) (hR : GRead f (fun i => G (pl i)) pl) :
    Bot (c := f.c) (GlobalTheory.BaseChain.com W) (stZero W) (f.g.b 0) G := by
  refine ⟨GlobalTheory.BaseChain.com_is W hP, rfl, stZero_is W hP hm, ?_, pg_isTypePlaces W, ?_, ?_, ?_⟩
  · have h := hv.b 0
    rw [ht.b 0] at h
    exact h
  · intro PP
    obtain ⟨i, rfl⟩ := pl.surjective PP
    exact ⟨(hR.idem i).1, (hR.idem i).2, fun a ha => hR.frame i 0 a ha⟩
  · intro g
    refine (hR.lev g).1.trans ⟨fun h PP => ?_, fun h i => h (pl i)⟩
    obtain ⟨i, rfl⟩ := pl.surjective PP
    exact h i
  · intro g x hx
    have h := (hR.lev g.1).2 g.2 (fun i => x (pl i)) (fun i => hx (pl i))
    exact h.trans (Equiv.prod_comp pl (fun PP => (G PP).S.P.lam (x PP)))
end GlobalTheory.LevZero
