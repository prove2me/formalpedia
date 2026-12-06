-- Prove2me | solution 2 for GlobalTheory.Mem.Top.V4.Model.exists_stages_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:02:16.300354+00:00
-- url     : https://prove2.me/submissions/80f5adb4-37cc-4d6f-a690-1cf918287bd5

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_80.hex_4b.Thm_GlobalTheory_Mem_Top_V4_Model_del_of_over
import Theorems.hex_19.hex_67.Thm_GlobalTheory_Mem_Top_V4_Model_exists_rowLay_of
import Theorems.hex_b4.hex_d3.Thm_GlobalTheory_Mem_Top_V4_Model_hasLetters_of_over
import Theorems.hex_cb.hex_cb.Thm_GlobalTheory_Mem_Top_V4_Model_exists_muIsW
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable (hH : DC.HostExQ) (hLP : LevelPrime) (hSP : SmallPrimeOne) (h2b : StandardLattice.SiegelMassRatioCM)
namespace GlobalTheory.Mem.Top.V4.Model
theorem _root_.solution (K : Ctx) (B : Base) (hO : K.Over B.toPre) (f : Fr B.toPre) (T : TwDat B) (Wt : Set B.places.Pl)
    (hc : ∀ w, B.places.conj w ∈ Wt ↔ w ∈ Wt) (hs : ∀ w ∈ Wt, B.places.resChar w ∈ T.pl) (hu : ∀ w, w ∉ Wt → T.psi w = 1) :
    ∃ (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (N : NStage B C W) (G : GJStage B C)
      (xi : C.Tup → HChar B.host.E), MuIsW ⟨B, C, W, V, S, N, G⟩ f T Wt xi ∧ DQ.MtStableAt (assemble B C W V S N G) ∧
      S.s.Del = (Delv K.s K.cD : ℚ) ∧ V.div.etaF = 6 * K.s.x ^ (-K.C.P.CF) ∧
      ∃ p0 Z, RowLay (assemble B C W V S N G) p0 Z := by
  obtain ⟨C, W₀, V₀, S₀, N₀, G, xi, h⟩ := exists_muIsW B (hasLetters_of_over K _ hO) f T Wt hc hs hu
  obtain ⟨W, V, S, N, h1, h2, -, h4, h5, h6⟩ := exists_rowLay_of ⟨B, C, W₀, V₀, S₀, N₀, G⟩ (6 * K.s.x ^ (-K.C.P.CF))
  refine ⟨C, W, V, S, N, G, xi, ⟨h.inj, h.range, h.mu0, h.star, h.star', fun w => ?_, fun w hw => ?_, fun w hw => ?_, hs, hu⟩, h5,
    del_of_over K ⟨B, C, W, V, S, N, G⟩ hO, h4, h6⟩
  · exact (congrArg xi (congrFun h2 w)).trans (h.tw w)
  · exact (congrFun h1 w).trans ((h.on w hw).trans (congrFun h2 w).symm)
  · exact (congrFun h1 w).trans (h.off w hw)
end GlobalTheory.Mem.Top.V4.Model
