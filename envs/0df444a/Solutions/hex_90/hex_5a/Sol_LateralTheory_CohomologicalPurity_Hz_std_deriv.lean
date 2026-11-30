-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.std_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:48:00.828669+00:00
-- url     : https://prove2.me/submissions/ef0788a9-9491-44db-9c5b-7df51fed9db0

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_60.hex_e9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootStdPf
import Theorems.hex_fa.hex_4b.Thm_LateralTheory_CohomologicalPurity_Hz_std_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution {A : Type} [CommRing A] (f : A[X]) (a : A) :
    f.derivative.eval a = (f /ₘ (X - C a)).eval a := by
  have h : f.derivative.eval a = (derivative ((X - C a) * (f /ₘ (X - C a)) + C (f.eval a))).eval a :=
    congrArg (fun p => (derivative p).eval a) (std_decomp f a)
  rw [h]; simp [derivative_mul]
end LateralTheory.CohomologicalPurity.Hz
