-- Prove2me | solution 1 for GroundTheory.Global.algebraMap_mem_idealFiniteAdeles_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:09:31.514159+00:00
-- url     : https://prove2.me/submissions/0fdde374-f578-41f0-878d-96657c6f5b55

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_17.hex_ba.Thm_GroundTheory_Global_mem_fractionalIdeal_iff_forall_valuation_le
import Theorems.hex_1e.hex_fc.Thm_GroundTheory_Global_mem_idealFiniteAdeles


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
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (k : K) :
    algebraMap K 𝔸ᶠ[K] k ∈ idealFiniteAdeles I ↔ k ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [mem_idealFiniteAdeles, mem_fractionalIdeal_iff_forall_valuation_le]
  refine forall_congr' fun v ↦ ?_
  change Valued.v (k : v.adicCompletion K) ≤ _ ↔ _
  rw [valuedAdicCompletion_eq_valuation']
end GroundTheory.Global
