-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.hens_q_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:13.48537+00:00
-- url     : https://prove2.me/submissions/2e8339a0-543f-4c3c-a457-d0f10a921524

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Definitions.hex_9d.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootHensPf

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
theorem _root_.solution {A : Type} [CommRing A] (f : A[X]) (a : A) (hf : f.Monic) :
    (f /ₘ (X - C a)).eval a = f.derivative.eval a := by
  have h : C (f.eval a) + (X - C a) * (f /ₘ (X - C a)) = f := by
    rw [← Polynomial.modByMonic_X_sub_C_eq_C_eval]; exact Polynomial.modByMonic_add_div f _
  conv_rhs => rw [← h]
  simp [derivative_mul]
end LateralTheory.CohomologicalPurity.Hz
