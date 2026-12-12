-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStart.intWt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:54.082152+00:00
-- url     : https://prove2.me/submissions/762e20e6-5c5d-48fe-9fff-cb7845ada32d

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRep
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_05.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfCommute
import Theorems.hex_a0.hex_2b.Thm_GlobalTheory_CompanionTheory_RgStart_exists_emb
import Theorems.hex_d4.hex_af.Thm_CompanionTheory_D_gk_HC_integral_weights
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a9.hex_93.Thm_GlobalTheory_RealBessel_IsFrame_exists_emb
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5b.hex_bd.Thm_GlobalTheory_ToricDistribution_exists_emb
import Theorems.hex_7e.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_emb_1690c8e74711
import Theorems.hex_32.hex_f8.Thm_P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStart
open Formalism.REAL (GlRel KHighest IsWeight qdet)
open CompanionTheory.D.LK (IsKMod)
open CompanionTheory.RgExh
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace GlobalTheory.CompanionTheory.RgStart
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ)
    (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ) (hK : IsKMod ε σ D E) :
    IntWt ⟨D, E, hK.gl⟩ := by
  intro μ x hx0 hx a
  obtain ⟨ι, hι, hKF, hc⟩ := exists_emb hσ hirr hK
  by_contra hno
  have hne : ∀ m : ℤ, (m : ℂ) ≠ (μ a : ℂ) := fun m hm => hno ⟨m, by exact_mod_cast hm.symm⟩
  let T : Module.End ℂ (ReciprocityTheory.ChartRestriction.DS.smD ε σ) := ReciprocityTheory.ChartRestriction.DS.smE ε σ a a
  have h1 : ι x ∈ T.eigenspace (μ a : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    change ReciprocityTheory.ChartRestriction.DS.smE ε σ a a (ι x) = _
    rw [hc]
    have : E a a x = (μ a : ℂ) • x := hx a
    rw [this, map_smul]
  have h2 : ι x ∈ ⨆ j, ⨆ (_ : j ≠ (μ a : ℂ)), T.eigenspace j := by
    have hle : Submodule.span ℂ {w : ReciprocityTheory.ChartRestriction.DS.smD ε σ | w ∈ CompanionTheory.D.gk.HC.KF ε σ ∧
        ∃ ν : Fin n → ℤ, ∀ b, ReciprocityTheory.ChartRestriction.DS.smE ε σ b b w = (ν b : ℂ) • w} ≤
        ⨆ j, ⨆ (_ : j ≠ (μ a : ℂ)), T.eigenspace j := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨-, ν, hν⟩
      have hw : w ∈ T.eigenspace (ν a : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        exact hν a
      exact (le_iSup₂_of_le (f := fun j (_ : j ≠ (μ a : ℂ)) => T.eigenspace j) (ν a : ℂ) (hne _) le_rfl) hw
    exact hle (CompanionTheory.D.gk.HC.integral_weights n ε H σ hσ hirr _ (hKF x))
  have hz : ι x = 0 := by
    have := (Module.End.eigenspaces_iSupIndep T (μ a : ℂ))
    exact (Submodule.disjoint_def.1 this) _ h1 h2
  exact hx0 (hι (by rw [hz, map_zero]))
end GlobalTheory.CompanionTheory.RgStart
