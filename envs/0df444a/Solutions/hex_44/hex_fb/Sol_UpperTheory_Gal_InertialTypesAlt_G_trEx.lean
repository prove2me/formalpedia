-- Prove2me | solution 1 for UpperTheory.Gal.InertialTypesAlt.G.trEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T04:11:43.204699+00:00
-- url     : https://prove2.me/submissions/7222bce3-6aaa-40cb-aa00-e84e469f5e85

import Definitions.hex_c2.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchPowAlt
import Definitions.hex_84.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_IsIntegralOpUntw
import Definitions.hex_3b.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_LocTw
import Definitions.hex_87.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_ChiBasic
import Definitions.hex_e8.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExTwist
import Definitions.hex_46.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocIff
import Definitions.hex_f8.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursIff
import Definitions.hex_1f.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursBasics
import Definitions.hex_3a.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_TrEx
import Theorems.hex_ed.hex_bc.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IsSphEig_twist
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_72.hex_67.Thm_Formalism_FourierDecayAlt_P_S6x2_locTw
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_2a.hex_89.Thm_UpperTheory_ConvolutionTheory_C_occursBasics
import Theorems.hex_2f.hex_8c.Thm_UpperTheory_ConvolutionTheory_C_occursIff
import Theorems.hex_f6.hex_fd.Thm_UpperTheory_ConvolutionTheory_Dp_exTwist
import Theorems.hex_1f.hex_e6.Thm_UpperTheory_ConvolutionTheory_Dp_locIff
import Theorems.hex_e5.hex_c8.Thm_UpperTheory_Gal_InertialTypesAlt_G_chiBasic
import Theorems.hex_de.hex_cb.Thm_UpperTheory_Gal_InertialTypesAlt_G_locTw
import Theorems.hex_b5.hex_cd.Thm_UpperTheory_Gal_InertialTypesAlt_G_trTw
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory.Gal.InertialTypesAlt.G
namespace UpperTheory.Gal.InertialTypesAlt.G
theorem _root_.solution :
    UpperTheory.Gal.InertialTypesAlt.G.TrEx := by
  intro K _ _ _ n hn π v _ _ m hm τ hτ f hf
  haveI := hm
  let μ : Measure (normOneGL K n) := Measure.haar
  obtain ⟨χ, -, V, hV⟩ := Dp.exTwist K n μ π hn
  obtain ⟨⟨τ₁, h₁⟩, htw⟩ := locTw K n hn π χ v τ hτ
  obtain ⟨e, he⟩ := htw τ₁ h₁
  have hocc : Occurs μ V v τ₁ :=
    (occursIff K n μ V hV.summand v τ₁).2 ((Dp.locIff K n μ (π.twist χ) V hV v τ₁).1 h₁)
  obtain ⟨-, -, h₃⟩ := occursBasics K n μ V v m hV.summand
  obtain ⟨z, hz⟩ := h₃ τ₁ hocc (fun g => f g * chiAt n χ⁻¹ v g) ((chiBasic K n χ⁻¹ v).2.2 f hf)
  have ht := (trTw _ m (chiAt n χ v) τ τ₁ e he (fun g => f g * chiAt n χ⁻¹ v g) z).1.2 hz
  have hfun : (fun g => f g * chiAt n χ⁻¹ v g * chiAt n χ v g) = f := by
    funext g
    have h := (chiBasic K n χ v).2.1 g
    rw [mul_assoc, mul_comm (chiAt n χ⁻¹ v g), h, mul_one]
  rw [hfun] at ht
  exact ⟨z, ht⟩
end UpperTheory.Gal.InertialTypesAlt.G
