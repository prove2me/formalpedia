-- Prove2me | solution 1 for Formalism.L2.TSelF.tiedRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:22:41.559698+00:00
-- url     : https://prove2.me/submissions/d3180ba3-60bc-4739-8fd6-e7782534d63f

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2
namespace Formalism.L2
namespace TSelF
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (s : TSelF Fm) :
    ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, TiedRec (Fm.ex x hx i) :=
  ⟨s.1, fun x hx h i => ⟨s.2 x hx h i⟩⟩
end TSelF
end Formalism.L2
