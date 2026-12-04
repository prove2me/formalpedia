-- Prove2me | solution 1 for GroundTheory.Global.exists_norm_thetaIntegral_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:24.438251+00:00
-- url     : https://prove2.me/submissions/c00d9aae-934c-48da-a1af-14b07a508a1d

import Mathlib
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Theorems.hex_1a.hex_8e.Thm_GroundTheory_Global_exists_norm_adelicTheta_sub_le
import Theorems.hex_70.hex_71.Thm_GroundTheory_Global_thetaIntegral_sub_thetaConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) (χ : HeckeCharacter K) (r : ℕ) :
    ∃ M : ℝ, ∀ t : {x : ℝ // 0 < x}, 1 ≤ (t : ℝ) →
      ‖thetaIntegral w F χ t - thetaConstant F χ‖ ≤ ((t : ℝ) ^ r)⁻¹ * M := by
  have hC : IsCompact ((Subtype.val : normOneSubgroup K → IdeleGroup K) ''
      closure (normOneFundamentalDomain K)) :=
    (isCompact_closure_normOneFundamentalDomain K).image continuous_subtype_val
  obtain ⟨M, hM⟩ := exists_norm_adelicTheta_sub_le w hF hC r
  refine ⟨M * (normOneMeasure K).real (normOneFundamentalDomain K), fun t ht ↦ ?_⟩
  rw [thetaIntegral_sub_thetaConstant w hF χ t, ← mul_assoc]
  refine norm_setIntegral_le_of_norm_le_const (normOneMeasure_normOneFundamentalDomain_lt_top K)
    fun u hu ↦ ?_
  rw [norm_mul, Circle.norm_coe, mul_one]
  exact hM _ ⟨u, subset_closure hu, rfl⟩ t ht
end GroundTheory.Global
