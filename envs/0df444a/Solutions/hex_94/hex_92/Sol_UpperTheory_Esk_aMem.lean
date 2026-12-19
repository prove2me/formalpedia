-- Prove2me | solution 1 for UpperTheory.Esk.aMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T18:53:57.936929+00:00
-- url     : https://prove2.me/submissions/0965c6d7-a88b-48e5-950c-0286e2a0315c

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_91.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_44.hex_ed.Thm_UpperTheory_Esk_CompactSubgroupMembership_mem_Ov
import Theorems.hex_74.hex_f5.Thm_UpperTheory_Esk_CompactSubgroupMembership_integral_transvection_mem_slIntegers_conjugate_zero
import Theorems.hex_45.hex_70.Thm_UpperTheory_Esk_CompactSubgroupMembership_Kc_le
import Theorems.hex_ae.hex_07.Thm_UpperTheory_Esk_CompactSubgroupMembership_mem_Hc
import Theorems.hex_86.hex_5f.Thm_UpperTheory_Esk_CompactSubgroupMembership_k_prop
import Theorems.hex_7d.hex_9f.Thm_UpperTheory_Esk_CompactSubgroupMembership_int_iff
import Theorems.hex_1f.hex_a4.Thm_UpperTheory_Esk_CompactSubgroupMembership_den_ex
import Theorems.hex_d3.hex_29.Thm_UpperTheory_Esk_CompactSubgroupMembership_unit_scalar_mem_maximal_compact
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_19.hex_18.Thm_Formalism_L2_Ker_Seam_int_iff
import Theorems.hex_35.hex_6e.Thm_Formalism_L2_SG_Pf_LatDict_int_iff
import Theorems.hex_32.hex_ae.Thm_Formalism_L2_SG_Pf_LocVolPrim_int_iff
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_08.hex_35.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_mem_Ov
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_3a.hex_e9.Thm_PI_LocDualGen_EpS_int_iff
import Theorems.hex_d3.hex_a2.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_mem_Ov
import Theorems.hex_4e.hex_3a.Thm_PI_VolStabS_int_iff
import Theorems.hex_e1.hex_58.Thm_PI_VolStabW_int_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory.Esk.CompactSubgroupMembership
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.AMem := by
  intro F _ _
  exact ⟨fun g => integral_transvection_mem_slIntegers_conjugate_zero, fun x => mem_Ov, Kc_le, mem_Hc, fun k hk w => k_prop hk w, int_iff, den_ex,
    fun u hu => unit_scalar_mem_maximal_compact hu⟩
end UpperTheory.Esk
