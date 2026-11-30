-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.inv_mem_locR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:50:35.889312+00:00
-- url     : https://prove2.me/submissions/a5a95598-ebeb-4444-bbec-70da0a216e38

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_a2.hex_31.Thm_GlobalTheory_Mass_Hyperplane_cj_coe
import Theorems.hex_a0.hex_0c.Thm_GlobalTheory_Mass_Hyperplane_mem_hcompl
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Mass_Hyperplane_mem_locId
import Theorems.hex_72.hex_09.Thm_GlobalTheory_Mass_Hyperplane_cj_mem_hcompl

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
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P.IsPrime) {a : K} (ha : a ∈ locR (K := K) P) (h1 : a ∉ locId P)
    (h2 : star a ∉ locId P) : a⁻¹ ∈ locR (K := K) P := by
  obtain ⟨s, hs, r, hr⟩ := mem_locR.1 ha
  have ha0 : a ≠ 0 := fun H => h1 (H ▸ Submodule.zero_mem _)
  refine mem_locR.2 ⟨r, (mem_hcompl hP r).2 ⟨fun H => h1 (mem_locId.2 ⟨s, hs, r, H, hr⟩), fun H =>
    h2 (mem_locId.2 ⟨cj K s, cj_mem_hcompl hP hs, cj K r, H, by rw [cj_coe, cj_coe, hr, star_mul']⟩)⟩, s, ?_⟩
  rw [hr]
  field_simp
end GlobalTheory.Mass.Hyperplane
