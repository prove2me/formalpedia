-- Prove2me | solution 2 for TDLC.evalHomotopyStepI_beta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:19.500394+00:00
-- url     : https://prove2.me/submissions/3ab3f17e-1035-4228-b8eb-6a744e075861

import Definitions.hex_a2.hex_c5.Def_TDLC_Solution
set_option autoImplicit true
open TDLC
universe u
theorem solution {A B : Type u} (f : A → B) (x : A) :
    (evalHomotopyStepI (.beta f)).family x = Step.beta f x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
