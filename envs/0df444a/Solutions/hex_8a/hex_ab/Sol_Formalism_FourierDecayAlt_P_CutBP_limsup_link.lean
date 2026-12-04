-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.limsup_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:43:24.498967+00:00
-- url     : https://prove2.me/submissions/0e2e2656-30e1-4d6a-a1f8-96599f8cc304

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
import Theorems.hex_4d.hex_91.Thm_Formalism_FourierDecayAlt_P_CutBP_enn_nnnorm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_21.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_enn_nnnorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.crystallineComparison Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution {α : Type} {F : Filter α} (g : α → ℂ) (m : α → ℂ) (Nk : ℂ → ℂ → ℂ) (σ : ℂ) (κ₁ : ℝ)
    (hκ₁ : 0 ≤ κ₁) (hm : Tendsto m F (𝓝[≠] 0))
    (he : ∀ᶠ x in F, ‖Nk (m x) ((m x)⁻¹ + σ)⁻¹‖ = κ₁ * ‖g x‖) :
    ENNReal.ofReal κ₁ * limsup (fun x => (‖g x‖₊ : ℝ≥0∞)) F ≤
      limsup (fun t : ℂ => (‖Nk t (t⁻¹ + σ)⁻¹‖₊ : ℝ≥0∞)) (𝓝[≠] 0) := by
  have heq : (fun x => (‖Nk (m x) ((m x)⁻¹ + σ)⁻¹‖₊ : ℝ≥0∞)) =ᶠ[F]
      fun x => ENNReal.ofReal κ₁ * (‖g x‖₊ : ℝ≥0∞) := by
    filter_upwards [he] with x hx
    rw [enn_nnnorm, enn_nnnorm, hx, ENNReal.ofReal_mul hκ₁]
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top, ← limsup_congr heq]
  calc limsup (fun x => (‖Nk (m x) ((m x)⁻¹ + σ)⁻¹‖₊ : ℝ≥0∞)) F
      = limsup (fun t : ℂ => (‖Nk t (t⁻¹ + σ)⁻¹‖₊ : ℝ≥0∞)) (map m F) :=
        Filter.limsup_comp (fun t : ℂ => (‖Nk t (t⁻¹ + σ)⁻¹‖₊ : ℝ≥0∞)) m F
    _ ≤ _ := limsup_le_limsup_of_le hm
end Formalism.FourierDecayAlt.P.CutBP
