-- Prove2me | solution 2 for GlobalTheory.Mem.Top.V4.Model.mem_of_ramD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:27:10.484212+00:00
-- url     : https://prove2.me/submissions/b660462e-91b4-424a-9200-a744642ac9b1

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
import Theorems.hex_20.hex_29.Thm_GlobalTheory_Mem_Top_V4_Model_framD_neg
import Theorems.hex_46.hex_36.Thm_Formalism_BasicNotions_FvalP_d
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
namespace GlobalTheory.Mem.Top.V4.Model
theorem _root_.solution {K : Ctx} {X : Stages} {f : Fr X.B.toPre} {T : TwDat X.B} (c : Core K X f T) (L : SizeData₂ X.toD7) (a : L.sc = K.s)
    (b : WtEq L K.a K.b) (d : Val K.C K.cD K.ch L) (w : X.B.places.Pl)
    (hg : X.B.places.resChar w ∉ L.gTypes) (hw : X.toD7.host.cls (X.B.places.resChar w) = PrimeClass.ramD) : w ∈ c.Wt := by
  by_contra hn
  have hm : 1 ≤ X.toD7.R.m := by have := X.toD7.R.two_le_m; omega
  have h := c.fval L a b d w hn 1 (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
  have e : Fval L 1 w = FRamD X.toD7 1 := FvalP_d L 1 hg hw
  exact (framD_neg L 1 le_rfl hm).ne (e.symm.trans h)
end GlobalTheory.Mem.Top.V4.Model
