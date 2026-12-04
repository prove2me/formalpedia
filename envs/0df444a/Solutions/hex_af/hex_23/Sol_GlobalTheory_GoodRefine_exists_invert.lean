-- Prove2me | solution 1 for GlobalTheory.GoodRefine.exists_invert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:40.881547+00:00
-- url     : https://prove2.me/submissions/15b8fab6-4d2c-4995-92c8-449362bd7507

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_67.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AdjoinRatiosOfSpanEqTop
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRefinedFlagChartIntegralPointsInOpen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_25.hex_b8.Thm_GlobalTheory_adjoin_ratios_of_span_eq_top
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.GoodRefine
namespace GlobalTheory.GoodRefine
theorem _root_.solution {K Ω L V : Type} [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L] [CommRing V]
    [IsDomain V] [ValuationRing V] [Algebra V L] [IsFractionRing V L] (R : Subalgebra K Ω) (g : R) (ψ : R →ₐ[K] L)
    (hg : ψ g ≠ 0) :
    ∃ (R₀ : Subalgebra K Ω) (hle : R ≤ R₀) (ψ₀ : R₀ →ₐ[K] L) (h : R₀), (g : Ω) ≠ 0 ∧ (g : Ω)⁻¹ ∈ R₀ ∧
      (Algebra.Smooth K R → Algebra.Smooth K R₀) ∧ ψ₀.comp (Subalgebra.inclusion hle) = ψ ∧ (h : Ω) ≠ 0 ∧
      (h : Ω)⁻¹ ∈ R₀ ∧ ψ₀ h ∈ (algebraMap V L).range ∧
      ∀ R' : Subalgebra K Ω, R ≤ R' → (h : Ω) ∈ R' → (h : Ω)⁻¹ ∈ R' → R₀ ≤ R' := by
  have hg0 : (g : Ω) ≠ 0 := fun h0 => hg (by rw [show g = 0 from Subtype.ext h0, map_zero])
  obtain ⟨hle, hinv, hsm, hext⟩ := GlobalTheory.adjoin_ratios_of_span_eq_top K Ω R 2 ![1, g] 1
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one) hg0 _ rfl
  obtain ⟨ψ₀, hc, hr⟩ := hext L ψ hg
  have hmin : ∀ R' : Subalgebra K Ω, R ≤ R' → (g : Ω)⁻¹ ∈ R' →
      Algebra.adjoin K ((R : Set Ω) ∪ Set.range fun i => ((![1, g] i : R) : Ω) / ((![1, g] 1 : R) : Ω)) ≤ R' := by
    intro R' h1 h2
    apply Algebra.adjoin_le
    rintro z (hz | ⟨i, rfl⟩)
    · exact h1 hz
    · beta_reduce
      rw [div_eq_mul_inv]
      exact R'.mul_mem (h1 (![1, g] i).2) h2
  have e1 : ψ₀ (Subalgebra.inclusion hle g) = ψ g := DFunLike.congr_fun hc g
  rcases ValuationRing.isInteger_or_isInteger V (ψ g) with hi | hi
  · refine ⟨_, hle, ψ₀, Subalgebra.inclusion hle g, hg0, hinv, hsm, hc, hg0, hinv, ?_, fun R' h1 _ h3 => hmin R' h1 h3⟩
    rw [e1]; exact hi
  · refine ⟨_, hle, ψ₀, ⟨_, hinv⟩, hg0, hinv, hsm, hc, inv_ne_zero hg0, ?_, ?_, fun R' h1 h2 _ => hmin R' h1 h2⟩
    · change ((g : Ω)⁻¹)⁻¹ ∈ _
      rw [inv_inv]; exact hle g.2
    · have e2 : ψ₀ ⟨_, hinv⟩ = (ψ g)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← e1, ← map_mul, ← map_one ψ₀]
        congr 1
        exact Subtype.ext (inv_mul_cancel₀ hg0)
      rw [e2]; exact hi
end GlobalTheory.GoodRefine
