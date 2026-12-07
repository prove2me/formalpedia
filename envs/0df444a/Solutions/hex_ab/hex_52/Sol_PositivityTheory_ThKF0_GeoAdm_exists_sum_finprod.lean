-- Prove2me | solution 1 for PositivityTheory.ThKF0.GeoAdm.exists_sum_finprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:50:44.328308+00:00
-- url     : https://prove2.me/submissions/0e4086cb-0e82-4cea-bccf-3e07413ff205

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_fc.hex_60.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ExistsScaledIntegralLatticeSubset
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_IndicatorCosetScaledIntegralEqRestrictedProductStatement
import Definitions.hex_7c.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoAdm
import Theorems.hex_ce.hex_1f.Thm_PositivityTheory_ThKF0_GeoAdm_boxS
import Theorems.hex_17.hex_38.Thm_PositivityTheory_ThKF0_GeoAdm_exists_sum_cosets
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.GeoAdm
open GlobalTheory.EvAdm
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.GeoAdm
theorem _root_.solution {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ GlobalTheory.WeilM.SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (φ : Fin m → ∀ v : HeightOneSpectrum (𝓞 F), (κ → Fv F v) → ℂ),
      (∀ k v, φ k v ∈ GlobalTheory.WeilM.SB (κ → Fv F v)) ∧
      (∀ k, ∀ᶠ v in cofinite, φ k v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) ∧
      g = ∑ k, c k • fun y => ∏ᶠ v, φ k v fun i => evalV F v (y i) := by
  obtain ⟨a, ha, R, hR⟩ := exists_sum_cosets hg
  choose ψ hψSB hψcof hψeq using fun r => boxS F κ a r ha
  refine ⟨R.card, fun k => g (R.equivFin.symm k), fun k => ψ (R.equivFin.symm k),
    fun k v => hψSB _ v, fun k => hψcof _, ?_⟩
  have key : ∀ r, Set.indicator {y | y - r ∈ scaledInt F κ a} (fun _ => (1 : ℂ)) =
      fun y : κ → FiniteAdeleRing (𝓞 F) F => ∏ᶠ v, ψ r v fun i => evalV F v (y i) := fun r => funext (hψeq r)
  calc g = ∑ r ∈ R, g r • Set.indicator {y | y - r ∈ scaledInt F κ a} (fun _ => (1 : ℂ)) := hR
    _ = ∑ r ∈ R, g r • fun y : κ → FiniteAdeleRing (𝓞 F) F => ∏ᶠ v, ψ r v fun i => evalV F v (y i) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [key r]
    _ = _ := by
        rw [← Finset.sum_coe_sort R]
        exact (Equiv.sum_comp R.equivFin.symm
          (fun r : R => g r • fun y : κ → FiniteAdeleRing (𝓞 F) F => ∏ᶠ v, ψ r v fun i => evalV F v (y i))).symm
end PositivityTheory.ThKF0.GeoAdm
