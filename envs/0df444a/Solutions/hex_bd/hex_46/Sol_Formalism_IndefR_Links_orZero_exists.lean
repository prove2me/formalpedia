-- Prove2me | solution 1 for Formalism.IndefR.Links.orZero_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:04:42.988865+00:00
-- url     : https://prove2.me/submissions/efa2fd0c-d2bb-4e3e-a0bc-aff724dbc07b

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Links
theorem _root_.solution {X : Type} [Zero X] (p : X → Prop) : ∃ x, OrZero p x := by
  by_cases h : ∃ y, p y
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, fun _ => hy, fun hn => absurd ⟨y, hy⟩ hn⟩
  · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩
end Formalism.IndefR.Links
