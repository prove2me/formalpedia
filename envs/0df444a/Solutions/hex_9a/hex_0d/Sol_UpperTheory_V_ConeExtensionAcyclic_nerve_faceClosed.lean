-- Prove2me | solution 1 for UpperTheory.V.ConeExtensionAcyclic.nerve_faceClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:32.015051+00:00
-- url     : https://prove2.me/submissions/9e8c05d5-42a6-4c82-93e6-a6d4d22aa6b1

import Mathlib
import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open UpperTheory UpperTheory.V UpperTheory.V.ConeExtensionAcyclic
namespace UpperTheory.V.ConeExtensionAcyclic
theorem _root_.solution {I F : Type*} (X : Set F) (A : I → Set F) : FaceClosed (nerve X A) := by
  intro n t ht j
  obtain ⟨x, hx, hA⟩ := ht
  exact ⟨x, hx, fun i => hA (j.succAbove i)⟩
end UpperTheory.V.ConeExtensionAcyclic
