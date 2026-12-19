-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.fintype_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:43:17.082485+00:00
-- url     : https://prove2.me/submissions/574ab1f3-5446-4cee-991f-bd202a0366a5

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_b9.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_FiniteTypes_FintypeHolds
import Theorems.hex_76.hex_c1.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_wl_fin
import Theorems.hex_0d.hex_97.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_sig_cont
import Theorems.hex_11.hex_7f.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_coeff_mem
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_bf.hex_bf.Thm_PositivityTheory_Rg_HF_GL_automorphicFormsFiniteGL
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open fintype
namespace PositivityTheory.Rg.BcB.E.E3
theorem _root_.solution : FinType := by
  intro E _ _ _ N K W m S hK hW hS hm
  have := wl_fin W
  have hF := PositivityTheory.Rg.HF.GL.automorphicFormsFiniteGL E N K hK (Module.Dual ℂ (Wl W)) (sig W) (sig_cont W)
    (fun τ u => ((m τ).map (u + ·)).prod)
  have hsub : S ⊆ GlobalTheory.Published.AutFinGL.forms K (sig W) (fun τ u => ((m τ).map (u + ·)).prod) := by
    intro φ hφ
    obtain ⟨h1, h2, h3⟩ := hS φ hφ
    exact ⟨h1, fun u hu => Subtype.ext (funext fun x => h2 u hu x), coeff_mem W φ h3,
      fun τ u => (hm τ).2 u φ (Submodule.subset_span hφ)⟩
  exact Submodule.finiteDimensional_of_le (Submodule.span_mono hsub)
end PositivityTheory.Rg.BcB.E.E3
