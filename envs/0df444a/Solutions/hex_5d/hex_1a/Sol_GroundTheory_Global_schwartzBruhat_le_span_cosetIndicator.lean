-- Prove2me | solution 1 for GroundTheory.Global.schwartzBruhat_le_span_cosetIndicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:04.727304+00:00
-- url     : https://prove2.me/submissions/77ca593f-7fe8-4eac-8e72-99270907d0c3

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_b4.hex_27.Thm_GroundTheory_Global_schwartzBruhatTensor_sum
import Theorems.hex_37.hex_b7.Thm_GroundTheory_Global_exists_eq_sum_cosetIndicator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution :
    schwartzBruhat K ≤ Submodule.span ℂ {F | ∃ (φ : 𝓢(mixedSpace K, ℂ))
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : 𝔸ᶠ[K]), F = schwartzBruhatTensor φ (cosetIndicator I b)} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨φ, g, hg, rfl⟩
  obtain ⟨I, s, hs⟩ := exists_eq_sum_cosetIndicator hg
  rw [hs, schwartzBruhatTensor_sum]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, I, b, rfl⟩)
end GroundTheory.Global
