-- Prove2me | solution 1 for GlobalTheory.Harm.map_mem_rowHighest_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:03:41.084109+00:00
-- url     : https://prove2.me/submissions/af5f16fd-afab-4596-92ba-7fdba498972d

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_Harm_map_rowAdd
import Theorems.hex_31.hex_db.Thm_GlobalTheory_Harm_map_mem_rowHighest
import Theorems.hex_aa.hex_ad.Thm_GlobalTheory_Harm_isHarmonic_map_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
variable {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ} {P : Poly R T p q κ}
namespace GlobalTheory.Harm
theorem _root_.solution {f : R →+* S} (hf : Function.Injective f) :
    MvPolynomial.map f P ∈ rowHighest S c c' ↔ P ∈ rowHighest R c c' := by
  refine ⟨fun hP => ?_, map_mem_rowHighest f⟩
  obtain ⟨h₁, h₂, h₃⟩ := mem_rowHighest_iff_rowAdd.1 hP
  refine mem_rowHighest_iff_rowAdd.2 ⟨(isHarmonic_map_iff hf).1 h₁,
    fun t r m hm => h₂ t r fun e => hm (hf ?_),
    fun t r r' hr s => map_injective f hf (by rw [map_rowAdd, map_intCast, h₃ t r r' hr])⟩
  rw [← coeff_map, e, map_zero]
end GlobalTheory.Harm
