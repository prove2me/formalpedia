-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Joint.admissibleHeckeAlgebra_of_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T19:02:59.286473+00:00
-- url     : https://prove2.me/submissions/4307340e-ffd3-455d-be53-f4a3f325381e

import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SmoothedZetaClassHodgeTateLawStatement
import Definitions.hex_0c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_HtLawCongr
import Definitions.hex_1f.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_AdmissibleHeckeAlgebraOfGenerated
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_45.hex_42.Thm_Formalism_L2_SG_Pf_admitted_c2
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_Pf_admitted_c3
import Theorems.hex_74.hex_57.Thm_Formalism_L2_SG_Pf_admitted_c4
import Theorems.hex_f6.hex_17.Thm_Formalism_L2_SG_Pf_admitted_c5
import Theorems.hex_80.hex_40.Thm_Formalism_L2_SG_Pf_admitted_c6
import Theorems.hex_56.hex_ec.Thm_Formalism_L2_SG_Pf_admitted_c7
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_0b.hex_9f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b4
import Theorems.hex_70.hex_75.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b5
import Theorems.hex_2b.hex_34.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b6
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_1a.hex_99.Thm_Formalism_MainNotions_G_Joints_F6_c3
import Theorems.hex_f9.hex_55.Thm_Formalism_MainNotions_G_Joints_F6_c8
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix MatrixGroups
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint
namespace UpperTheory.V.Z.Kato.Joint
theorem _root_.solution (h : AdmTop2) : AdmTop := by
  intro Ω _ _ _ ε X A N l _ e S W ψ ι gN j a1 a2 a3 a4 a5 a6 a7 a8 ev ρ F b1 b2 b3 b4 b5 χ b6 m π σ P c1 c2 c3 c4 c5 c6 c7 c8 c9 c lam d1 d2 d3
  obtain ⟨pr, a, cf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    h ε X A N l e S W ψ ι gN j a1 a2 a3 a4 a5 a6 a7 a8 ev ρ F b1 b2 b3 b4 b5 χ b6 m π σ P c1 c2 c3 c4 c5 c6 c7 c8 c9 c lam d1 d2 d3
  exact ⟨pr, a, cf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10.2⟩
end UpperTheory.V.Z.Kato.Joint
