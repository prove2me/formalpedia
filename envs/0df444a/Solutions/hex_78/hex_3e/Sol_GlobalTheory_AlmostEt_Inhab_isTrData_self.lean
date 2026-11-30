-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isTrData_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:53.804184+00:00
-- url     : https://prove2.me/submissions/f90a4d77-b4e4-4c11-bcb3-ee2f29abf417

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
theorem _root_.solution (B : Subalgebra A S) :
    IsTrData B B id (fun _ : Fin 1 => (1 : S)) (fun _ => 1) 1 where
  le := le_rfl
  e_mem := B.one_mem
  a_mem := fun _ => B.one_mem
  b_mem := fun _ => B.one_mem
  tr_mem := fun _ hx => hx
  tr_add := fun _ _ _ _ => rfl
  tr_mul := fun _ _ _ _ => rfl
  left := fun _ _ => by simp
  right := fun _ _ => by simp
  sum := by simp
end GlobalTheory.AlmostEt.Inhab
