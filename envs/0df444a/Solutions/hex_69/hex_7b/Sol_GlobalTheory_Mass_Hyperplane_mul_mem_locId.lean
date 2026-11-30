-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.mul_mem_locId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:36:34.478797+00:00
-- url     : https://prove2.me/submissions/3c768d99-67c7-45df-86dd-d4c7f019f8ca

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Mass_Hyperplane_mem_locId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution {P : Ideal (𝓞 K)} {a x : K} (ha : a ∈ locR (K := K) P) (hx : x ∈ locId P) :
    a * x ∈ locId P := by
  obtain ⟨s, hs, r, hr⟩ := mem_locR.1 ha
  obtain ⟨t, ht, q, hqP, hq⟩ := mem_locId.1 hx
  refine mem_locId.2 ⟨s * t, Submonoid.mul_mem _ hs ht, r * q, P.mul_mem_left _ hqP, ?_⟩
  rw [map_mul, map_mul, hr, hq]
  ring
end GlobalTheory.Mass.Hyperplane
