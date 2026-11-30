-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.local_multiplicity_one_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:44:32.407881+00:00
-- url     : https://prove2.me/submissions/5108b625-76f7-451c-b0f0-23867baf98fc

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_1a.hex_e1.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_inWb_of_zero
import Theorems.hex_40.hex_e5.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_haarW_one
import Theorems.hex_66.hex_af.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_psiS_scale_ne
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_lamSH
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (h : UnitaryLevelOperators.stJSZ) (D : D7) : LocalBesselAndTopKernel.MultiplicityOneUnitaryBranching D := by
  intro τ u H _ _ σ Wp _ _ π z B1 B2 hσ hπ hz hT hB1 hB2 _ _ _ _
  have hzW : inWb D.R.k D.R.rS z := inWb_of_zero z hz
  obtain ⟨μ, hμ⟩ := haarW_one z hzW hT
  obtain ⟨P, hP, hDS⟩ := id hσ
  have : CompleteSpace H := hDS.1
  obtain ⟨g, hg, hU⟩ := id hπ
  have : FiniteDimensional ℂ Wp := hU.2.1
  let L : LocBessel D.R.k D.R.rS :=
    { ε := epsSH D.R, lam := lamSH D.R (D.hc τ), hlam := Inh.obj_isHCParam_lamSH D.R (D.hc τ), z := z, z' := z,
      hz := ⟨hzW, hT⟩, hz' := ⟨hzW, hT⟩, u := fun i => ((D.hcW u τ).u i : ℝ), u' := fun i => ((D.hcW u τ).u i : ℝ),
      Hs := H, σ := σ, hσ := hσ, Wp := Wp, π := π, hπ := hπ, Wq := Wp, π' := π, hπ' := hπ,
      c := ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ), μW := μ, μW' := μ, hμW := hμ, hμW' := hμ,
      κN := 1 }
  obtain ⟨a, b, hab, hlin⟩ := h D.R.k D.R.rS L B1 B2 (psiS_scale_ne D) hB1 hB2
  by_cases hb : b = 0
  · left
    intro v hv
    have ha : a ≠ 0 := by
      rcases hab with h' | h'
      · exact h'
      · exact absurd hb h'
    have := hlin v hv
    rw [hb, zero_smul, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_left ha
  · right
    refine ⟨-(a / b), fun v hv => ?_⟩
    have h1 := hlin v hv
    have h2 : b • B2 v = -(a • B1 v) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    have h3 : B2 v = b⁻¹ • (b • B2 v) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [h3, h2, smul_neg, smul_smul, neg_smul]
    congr 2
    field_simp
end Formalism.MainNotions.SchurRelationsDiscreteSeries
