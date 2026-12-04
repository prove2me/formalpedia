-- Prove2me | solution 1 for P2M_GlobalTheory_T_isHopfIdeal_kerIdeal_of_bialgHom__b8e8eee14abb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:25.734687+00:00
-- url     : https://prove2.me/submissions/2e2b9e19-d730-4bd3-9c68-9b597f1fe200

import Mathlib
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHomStatement
import Theorems.hex_2d.hex_26.Thm_GlobalTheory_PDiv_isHopfIdeal_kerIdeal_of_bialgHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A B : Type) [CommRing k] [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B] (f : B →ₐc[k] A), (kerIdeal f).IsHopfIdeal k := by
  first | exact @GlobalTheory.PDiv.isHopfIdeal_kerIdeal_of_bialgHom | exact GlobalTheory.PDiv.isHopfIdeal_kerIdeal_of_bialgHom | (intros; apply GlobalTheory.PDiv.isHopfIdeal_kerIdeal_of_bialgHom <;> assumption)
end _root_.GlobalTheory.T
