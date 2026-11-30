-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.Spl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:18.951455+00:00
-- url     : https://prove2.me/submissions/24353c24-d8f2-4b48-8d07-2f8ed49b3ed7

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {A : Type} [CommRing A] {O : Type} [CommRing O] [Algebra O A] (S : Subalgebra O A)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {π a b f g : A} (hπ : π ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hf : Spl S π a f) (hg : Spl S π b g) :
    Spl S π (a * b) (f * g) := by
  obtain ⟨H1, h1, Y1, y1, rfl⟩ := hf
  obtain ⟨H2, h2, Y2, y2, rfl⟩ := hg
  refine ⟨H1 * H2, mul_mem h1 h2, a * H1 * Y2 + Y1 * (b * H2) + π * Y1 * Y2, ?_, by ring⟩
  exact add_mem (add_mem (mul_mem (mul_mem ha h1) y2) (mul_mem y1 (mul_mem hb h2))) (mul_mem (mul_mem hπ y1) y2)
end Formalism.MainNotions.G.symbolGeneratorData
