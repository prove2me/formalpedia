-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStart.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:48:45.955828+00:00
-- url     : https://prove2.me/submissions/d533e568-7fc1-495a-ac24-f065b93d9e5c

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRep
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_05.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfCommute
import Theorems.hex_08.hex_fc.Thm_CompanionTheory_D_gk_HC_K_finite_smooth_vectors
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_46.hex_8b.Thm_GlobalTheory_KFinIrr_smE_eq
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext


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
    ∃ ι : D →ₗ[ℂ] ReciprocityTheory.ChartRestriction.DS.smD ε σ, Function.Injective ι ∧
      (∀ x, ι x ∈ CompanionTheory.D.gk.HC.KF ε σ) ∧
      ∀ a b x, ReciprocityTheory.ChartRestriction.DS.smE ε σ a b (ι x) = ι (E a b x) := by
  have hle : D ≤ ReciprocityTheory.ChartRestriction.DS.smD ε σ := fun v hv =>
    (CompanionTheory.D.gk.HC.K_finite_smooth_vectors n ε H σ hσ hirr).1 v ((hK.mem v).1 hv)
  exact ⟨Submodule.inclusion hle, Submodule.inclusion_injective hle, fun x => (hK.mem x).1 x.2,
    fun a b x => Subtype.ext (GlobalTheory.KFinIrr.smE_eq hσ hK x (hle x.2) a b)⟩
end GlobalTheory.CompanionTheory.RgStart
