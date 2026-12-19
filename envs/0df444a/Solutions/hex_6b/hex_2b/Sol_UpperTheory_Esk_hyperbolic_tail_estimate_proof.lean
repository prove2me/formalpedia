-- Prove2me | solution 1 for UpperTheory.Esk.hyperbolic_tail_estimate_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:54:27.964069+00:00
-- url     : https://prove2.me/submissions/3cfb23eb-909f-43fa-bf7c-e92c14586982

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_aa.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTailEstimateProof
import Theorems.hex_42.hex_74.Thm_UpperTheory_Esk_FixedPointOrthogonalCases_zfinV
import Theorems.hex_30.hex_7c.Thm_UpperTheory_Esk_FixedPointOrthogonalCases_kfin
import Theorems.hex_fe.hex_39.Thm_UpperTheory_Esk_FixedPointOrthogonalCases_isOpen_fix
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_31.hex_2b.Thm_UpperTheory_V_Sd_Wc_kcTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.B1b → UpperTheory.Esk.H2a → UpperTheory.Esk.H2b → UpperTheory.Esk.H2c → UpperTheory.Esk.H2d := by
  intro hB hA hS hC F _ _ _ k c hc ω χ hω hχ hsg hk f φ hf hrel
  obtain ⟨hl, hK, hcent, C, hC'⟩ := hA F k c hc ω χ hω hχ hsg hk f φ hf hrel
  have hs : φ ∈ TR.Sm F 2 := hS F k c hc ω χ hω hχ hsg hk f φ hf hrel
  have hwl := hC F k c hc ω χ hω hχ hsg hk f φ hf hrel hs
  have hfix : ∀ u ∈ Kc c, TR.finRep F 2 u ⟨φ, hs⟩ = ⟨φ, hs⟩ := fun u hu => Subtype.ext (funext fun g => by
    change ((TR.rt F 2 (finGL F 2 u)) ⟨φ, hs⟩).1 g = φ g
    rw [TR.rt_apply]
    exact hK u hu g)
  refine ⟨hs, ⟨⟨hl, UpperTheory.Esk.FixedPointOrthogonalCases.isOpen_fix c hc _ hfix, UpperTheory.Esk.FixedPointOrthogonalCases.kfin hB k f ⟨φ, hs⟩ hrel,
    UpperTheory.Esk.FixedPointOrthogonalCases.zfinV k ω hω ⟨φ, hs⟩ hcent (fun v => (hwl v).1) (fun v => (hwl v).2),
    fun g => ⟨C, 0, fun y => by rw [pow_zero, mul_one]; exact hC' _⟩⟩,
    fun w u hu => hfix _ ((UpperTheory.V.Sd.Wc.kcTop F).2.2.2.2.2 c w u hu), hcent, fun v => (hwl v).1, fun v => (hwl v).2⟩⟩
end UpperTheory.Esk
