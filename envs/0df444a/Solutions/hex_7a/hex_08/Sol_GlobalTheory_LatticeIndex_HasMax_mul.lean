-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.HasMax.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:01:48.382271+00:00
-- url     : https://prove2.me/submissions/4db380a1-e00b-4215-aa6c-34662ff3d5a0

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {R K Γ : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
variable {w}
namespace GlobalTheory.LatticeIndex
namespace HasMax
theorem _root_.solution {I J : Submodule R K} {x y : Γ} (h : HasMax w I x) (h' : HasMax w J y) :
    HasMax w (I * J) (x * y) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => w.map_add_le ha hb)
    rw [map_mul]
    exact mul_le_mul' (h.1 a ha) (h'.1 b hb)
  · obtain ⟨a, ha, hax⟩ := h.2
    obtain ⟨b, hb, hby⟩ := h'.2
    exact ⟨a * b, Submodule.mul_mem_mul ha hb, by rw [map_mul, hax, hby]⟩
end HasMax
end GlobalTheory.LatticeIndex
