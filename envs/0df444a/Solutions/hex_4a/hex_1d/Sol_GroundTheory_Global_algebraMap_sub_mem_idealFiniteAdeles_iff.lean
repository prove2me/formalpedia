-- Prove2me | solution 1 for GroundTheory.Global.algebraMap_sub_mem_idealFiniteAdeles_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:20:02.295134+00:00
-- url     : https://prove2.me/submissions/c0ca94ef-19a4-44c1-8f6a-9e77b6f280d5

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_7e.hex_fe.Thm_GroundTheory_Global_algebraMap_mem_idealFiniteAdeles_iff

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
theorem _root_.solution {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {b : 𝔸ᶠ[K]}
    {ξ₀ : K} (hξ₀ : b - algebraMap K 𝔸ᶠ[K] ξ₀ ∈ idealFiniteAdeles I) (ξ : K) :
    algebraMap K 𝔸ᶠ[K] ξ - b ∈ idealFiniteAdeles I ↔ ξ - ξ₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [← algebraMap_mem_idealFiniteAdeles_iff, map_sub]
  have : algebraMap K 𝔸ᶠ[K] ξ - algebraMap K 𝔸ᶠ[K] ξ₀ =
      (algebraMap K 𝔸ᶠ[K] ξ - b) + (b - algebraMap K 𝔸ᶠ[K] ξ₀) := by abel
  rw [this, AddSubgroup.add_mem_cancel_right _ hξ₀]
end GroundTheory.Global
