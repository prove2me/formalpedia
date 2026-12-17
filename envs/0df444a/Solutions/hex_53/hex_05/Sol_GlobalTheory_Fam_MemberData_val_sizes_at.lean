-- Prove2me | solution 1 for GlobalTheory.Fam.MemberData.val_sizes_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:38:19.32367+00:00
-- url     : https://prove2.me/submissions/214da538-32f4-41e7-a107-9101a2903b4a

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowElevenLeSplitBound
import Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CollisionTypingsCompare
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembers
import Definitions.hex_89.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataNonvanishingAllMembers
import Theorems.hex_46.hex_ee.Thm_GlobalTheory_Fam_MemberData_val_congr
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_19.hex_ed.Thm_Formalism_FourierDecayAlt_P_Mx3_val_congr
import Theorems.hex_10.hex_40.Thm_Formalism_FourierDecayAlt_P_Mx4_val_congr
import Theorems.hex_7f.hex_d1.Thm_Formalism_HermitianLattices_Ext_L3_MeanB_val_congr
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_45.hex_42.Thm_Formalism_L2_SG_Pf_admitted_c2
import Theorems.hex_80.hex_40.Thm_Formalism_L2_SG_Pf_admitted_c6
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_EX_OB_LedPart_pt_val
import Theorems.hex_22.hex_97.Thm_GlobalTheory_EX_szRow_sizesAt
import Theorems.hex_be.hex_17.Thm_GlobalTheory_Ex_ThetaSeries_pt_val
import Theorems.hex_a2.hex_74.Thm_GlobalTheory_TorusCoord_val_congr
import Theorems.hex_35.hex_4d.Thm_GlobalTheory_TorusGrading_val_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.MemberData
namespace GlobalTheory.Fam.MemberData
theorem _root_.solution (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL) : GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p)
    (fun κ _ O _ _ => Std κ.C ∧ Val κ.C κ.cD κ.ch O.L ∧ SizesAt O.L) := by
  refine ⟨1, one_pos, fun eps C8 C5 c6 Cb he _ h52 _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun C hC _ _ => ?_⟩⟩
  obtain ⟨c1, h1⟩ := szRow_sizesAt eps he h52 C hC
  refine ⟨c1, fun cD hcD => ?_⟩
  obtain ⟨c2, h2⟩ := h1 cD hcD
  refine ⟨c2, fun ch hch _ => ?_⟩
  obtain ⟨x0, h3⟩ := h2 ch hch
  refine ⟨x0, fun K hK hx β _ c b _ => ?_⟩
  obtain ⟨e1, e2, e3, e4, -⟩ := hK
  have hv : Val C cD ch β.O.L := val_congr e1 e2 e3 (β.p.pt_val β.val)
  have hs : β.O.L.sc = K.s := β.sc
  refine ⟨hC, hv, h3 β.D β.O.L ?_ ?_ hv⟩
  · rw [hs]; exact e4
  · rw [hs]; exact hx
end GlobalTheory.Fam.MemberData
