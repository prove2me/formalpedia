-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isDerOn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:26.490626+00:00
-- url     : https://prove2.me/submissions/ddb892c5-15b7-45aa-8b77-d1bd5d3aeb6a

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution (B : Subalgebra A S) : IsDerOn B (fun _ : S => (0 : M)) :=
  ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ => rfl⟩
end GlobalTheory.AlmostEt.Inhab
