-- Prove2me | solution 1 for CrystallineSemistableComparison.RelDim.isOpen_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:15.176523+00:00
-- url     : https://prove2.me/submissions/5f8f6de8-bdcc-454b-858a-a3f6cd94194b

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.RelDim
theorem _root_.solution (n : ℕ) : IsOpen {x | Chart f n x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hU, V, hV, hx, e, h⟩
  exact ⟨V, fun y hy => ⟨U, hU, V, hV, hy, e, h⟩, V.isOpen, hx⟩
end CrystallineSemistableComparison.RelDim
