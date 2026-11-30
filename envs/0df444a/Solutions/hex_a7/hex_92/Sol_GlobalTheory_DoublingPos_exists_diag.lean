-- Prove2me | solution 1 for GlobalTheory.DoublingPos.exists_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:06:37.765515+00:00
-- url     : https://prove2.me/submissions/30ab14e0-0d6d-4fde-9c28-b87c0829ad56

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_1c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticOnNhdOrbitPolStatement
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_d6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPosStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_c1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirCentralAndOnHighestWeightStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_d3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExpStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompatStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishesStatement
import Definitions.hex_68.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfPositiveCoeffOrthogonalEmbeddingsStatement
import Definitions.hex_07.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjointStatement
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerEqOfIrreducibleStatement
import Definitions.hex_12.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEqStatement
import Definitions.hex_cf.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerCoeffEqOfIsometricAnalyticModulesStatement
import Definitions.hex_5f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingIntegralJointHarmonicPos
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_DoublingPos_prodAct_apply
import Theorems.hex_d2.hex_1b.Thm_GlobalTheory_DoublingPos_mem_wtSub
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_DoublingPos_mem_hwSub
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_6b.hex_82.Thm_GlobalTheory_LowGen_mem_hwSub
import Theorems.hex_45.hex_06.Thm_GlobalTheory_T_glBlock_finiteDim_module_structure
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MeasureTheory Matrix
open GlobalTheory.RealPar.KStabLie
noncomputable section
open GlobalTheory GlobalTheory.DoublingPos
variable {p q r s : ℕ}
namespace GlobalTheory.DoublingPos
theorem _root_.solution (M₁ M₂ : GKMod p q) {μ : Ix p q → ℚ} {v₁ : M₁.V} {v₂ : M₂.V}
    (h₁ : IsHW M₁.act μ v₁) (h₂ : IsHW M₂.act μ v₂) :
    ∃ E : Submodule ℂ (M₁.V × M₂.V), FiniteDimensional ℂ E ∧ (v₁, v₂) ∈ E ∧ KStable (prodAct M₁ M₂) E ∧
      (∀ N, (v₁, v₂) ∈ N → KStable (prodAct M₁ M₂) N → E ≤ N) ∧
      ∀ U, KStable (prodAct M₁ M₂) U → U ≤ E → U = ⊥ ∨ U = E := by
  obtain ⟨W₁, hW₁, hv₁, hK₁⟩ := M₁.kfin v₁
  obtain ⟨W₂, hW₂, hv₂, hK₂⟩ := M₂.kfin v₂
  have hK : KStable (prodAct M₁ M₂) (W₁.prod W₂) := fun Z hZ w hw => ⟨hK₁ Z hZ _ hw.1, hK₂ Z hZ _ hw.2⟩
  haveI hW : FiniteDimensional ℂ (W₁.prod W₂) := by
    exact Module.Finite.iff_fg.2 (Submodule.FG.prod (Module.Finite.iff_fg.1 hW₁) (Module.Finite.iff_fg.1 hW₂))
  have hlie : IsKLieAct (prodAct M₁ M₂) := by
    intro Y Z _ _
    refine LinearMap.ext fun w => ?_
    rw [prodAct_apply, M₁.lie Y Z, M₂.lie Y Z]
    rfl
  have hwt : ∀ w, w ∈ ⨆ ν : Ix p q → ℚ, wtSub (prodAct M₁ M₂) ν := by
    rintro ⟨x, y⟩
    have hx : ((x, 0) : M₁.V × M₂.V) ∈ ⨆ ν : Ix p q → ℚ, wtSub (prodAct M₁ M₂) ν := by
      refine Submodule.iSup_induction _ (motive := fun x => ((x, 0) : M₁.V × M₂.V) ∈
        ⨆ ν : Ix p q → ℚ, wtSub (prodAct M₁ M₂) ν) (M₁.wts x) (fun ν x hx => ?_) (Submodule.zero_mem _)
        (fun x y hx hy => by simpa using Submodule.add_mem _ hx hy)
      refine Submodule.mem_iSup_of_mem ν ?_
      rw [mem_wtSub] at hx ⊢
      intro a
      simp [prodAct_apply, hx a]
    have hy : ((0, y) : M₁.V × M₂.V) ∈ ⨆ ν : Ix p q → ℚ, wtSub (prodAct M₁ M₂) ν := by
      refine Submodule.iSup_induction _ (motive := fun x => ((0, x) : M₁.V × M₂.V) ∈
        ⨆ ν : Ix p q → ℚ, wtSub (prodAct M₁ M₂) ν) (M₂.wts y) (fun ν x hx => ?_) (Submodule.zero_mem _)
        (fun x y hx hy => by simpa using Submodule.add_mem _ hx hy)
      refine Submodule.mem_iSup_of_mem ν ?_
      rw [mem_wtSub] at hx ⊢
      intro a
      simp [prodAct_apply, hx a]
    simpa using Submodule.add_mem _ hx hy
  have hhw : IsHW (prodAct M₁ M₂) μ (v₁, v₂) := by
    refine ⟨fun h => h₁.1 (congrArg Prod.fst h), ?_⟩
    have a₁ := (mem_hwSub _ _ _).1 h₁.2
    have a₂ := (mem_hwSub _ _ _).1 h₂.2
    rw [mem_hwSub]
    exact ⟨fun a => by simp [prodAct_apply, a₁.1 a, a₂.1 a],
      fun a b hab => by simp [prodAct_apply, a₁.2 a b hab, a₂.2 a b hab]⟩
  have key := ((GlobalTheory.T.glBlock_finiteDim_module_structure p q _ _ hlie (W₁.prod W₂) hW hK (fun v _ => hwt v)).2.2.2 μ _ ⟨hv₁, hv₂⟩ hhw).2.2
  have hmin : ∀ N, (v₁, v₂) ∈ N → KStable (prodAct M₁ M₂) N →
      sInf {N | (v₁, v₂) ∈ N ∧ KStable (prodAct M₁ M₂) N} ≤ N := fun N h1 h2 => sInf_le ⟨h1, h2⟩
  refine ⟨sInf {N | (v₁, v₂) ∈ N ∧ KStable (prodAct M₁ M₂) N},
    Submodule.finiteDimensional_of_le (hmin (W₁.prod W₂) ⟨hv₁, hv₂⟩ hK), ?_, ?_, hmin, fun U hU hle => ?_⟩
  · exact Submodule.mem_sInf.2 fun N hN => hN.1
  · intro Z hZ w hw
    exact Submodule.mem_sInf.2 fun N hN => hN.2 Z hZ w (Submodule.mem_sInf.1 hw N hN)
  · exact (key U hU hle).imp id fun h => le_antisymm hle (hmin U h hU)
end GlobalTheory.DoublingPos
