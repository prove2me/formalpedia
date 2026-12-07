-- Prove2me | solution 1 for PositivityTheory.ThKF0.LineCore.nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:09.171841+00:00
-- url     : https://prove2.me/submissions/de3887ef-795a-46c2-ba09-c515ae6160c3

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_bb.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_Imports
import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariantStatement
import Definitions.hex_59.hex_b7.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LineCore
import Theorems.hex_dd.hex_ca.Thm_PositivityTheory_ThKF0_LineCore_ne_one
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_0b.Thm_GlobalTheory_SplitWeil_HasConductor_ne_one
import Theorems.hex_26.hex_32.Thm_GlobalTheory_T_adelic_character_rational_dual
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LineCore
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKF0.LineCore
theorem _root_.solution (hψ : IsStd ψ) (x : AF F) (hx : q x = 0 ∨ p2 x = 0)
    (h : ∀ a : F, ψ (x * algebraMap F (AF F) a) = 1) : x = 0 := by
  obtain ⟨b, rfl⟩ := (GlobalTheory.T.adelic_character_rational_dual F ψ hψ.1 (ne_one hψ) hψ.2.1).2 x h
  have : b = 0 := by
    rcases hx with hx | hx
    · exact (map_eq_zero_iff (q.comp (algebraMap F (AF F))) (RingHom.injective _)).1 hx
    · obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
      haveI : Nontrivial (Af F) := (evalV F ⟨p, hp, hp0⟩).domain_nontrivial
      exact (map_eq_zero_iff (p2.comp (algebraMap F (AF F))) (RingHom.injective _)).1 hx
  rw [this, map_zero]
end PositivityTheory.ThKF0.LineCore
