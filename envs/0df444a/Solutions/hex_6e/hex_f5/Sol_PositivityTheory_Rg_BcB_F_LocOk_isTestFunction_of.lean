-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LocOk.isTestFunction_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:33.384486+00:00
-- url     : https://prove2.me/submissions/4f3cb6dc-b610-4eb5-a7d7-a86de0785c71

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariant
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramified
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_5d.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BorelApproximation
import Definitions.hex_ec.hex_89.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ZeroContDiffOnSupported
import Definitions.hex_eb.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocOk
import Theorems.hex_3f.hex_aa.Thm_PositivityTheory_Rg_BcB_F_LocOk_lev_K
import Theorems.hex_62.hex_17.Thm_PositivityTheory_Rg_BcB_F_LocOk_idempotent_maximal_pair_indicator
import Theorems.hex_37.hex_58.Thm_PositivityTheory_Rg_BcB_F_LocOk_idem_of_lv
import Theorems.hex_3a.hex_d0.Thm_PositivityTheory_Rg_BcB_F_LocOk_maximal_pair_is_level
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_41.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_K
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LocOk
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.LocOk
theorem _root_.solution (h1 : IdemAlg) {a b : ℕ} (φ : ∀ w : Pl E, GLw a w × GLw b w → ℂ) (Q : Finset (Pl E))
    (hloc : ∀ w, ∃ L : Subgroup (GLw a w × GLw b w), IsLv L ∧ IsHecke L (φ w))
    (hout : ∀ w ∉ Q, φ w = idem (K2 a b w)) : IsTestP φ := by
  choose L hL hH using hloc
  choose K₁ K₂ h₁ h₂ he using hL
  let K₁' : ∀ w : Pl E, Subgroup (GLw a w) := fun w => if w ∈ Q then K₁ w else GlobalTheory.LFun.KGL w a
  let K₂' : ∀ w : Pl E, Subgroup (GLw b w) := fun w => if w ∈ Q then K₂ w else GlobalTheory.LFun.KGL w b
  have hcof : ∀ p : Pl E → Prop, (∀ w ∉ Q, p w) → ∀ᶠ w in Filter.cofinite, p w := fun p hp =>
    Filter.eventually_cofinite.2 (Q.finite_toSet.subset fun w hw => Classical.by_contradiction fun h => hw (hp w h))
  unfold IsTestP GlobalTheory.BCT.IsLevelFam GlobalTheory.BCT.IsTest
  refine ⟨K₁', K₂', ⟨fun w => ?_, hcof _ fun w hw => if_neg hw⟩, ⟨fun w => ?_, hcof _ fun w hw => if_neg hw⟩,
    fun w => ?_, hcof _ fun w hw => ?_⟩
  · by_cases hw : w ∈ Q
    · rw [show K₁' w = K₁ w from if_pos hw]; exact h₁ w
    · rw [show K₁' w = _ from if_neg hw]; exact lev_K a w
  · by_cases hw : w ∈ Q
    · rw [show K₂' w = K₂ w from if_pos hw]; exact h₂ w
    · rw [show K₂' w = _ from if_neg hw]; exact lev_K b w
  · show IsHecke ((K₁' w).prod (K₂' w)) (φ w)
    by_cases hw : w ∈ Q
    · rw [show K₁' w = K₁ w from if_pos hw, show K₂' w = K₂ w from if_pos hw, ← he w]; exact hH w
    · rw [show K₁' w = _ from if_neg hw, show K₂' w = _ from if_neg hw, hout w hw]
      exact idem_of_lv h1 (maximal_pair_is_level a b w)
  · rw [hout w hw, idempotent_maximal_pair_indicator]
end PositivityTheory.Rg.BcB.F.LocOk
