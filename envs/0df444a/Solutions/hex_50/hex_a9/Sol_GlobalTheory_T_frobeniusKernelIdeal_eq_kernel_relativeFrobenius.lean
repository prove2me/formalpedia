-- Prove2me | solution 1 for GlobalTheory.T.frobeniusKernelIdeal_eq_kernel_relativeFrobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:12:19.162397+00:00
-- url     : https://prove2.me/submissions/3ad731fc-0ccf-459e-ac27-79657bd32c4d

import Mathlib
import Definitions.hex_b5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobenius
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobeniusStatement
import Theorems.hex_ad.hex_a1.Thm_GlobalTheory_PDiv_frobKerIdeal_eq_kerIdeal_relFrob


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ), frobKerIdeal p R (G.A n) = kerIdeal ((relFrob h G).app n) := by
  first | exact @GlobalTheory.PDiv.frobKerIdeal_eq_kerIdeal_relFrob | exact GlobalTheory.PDiv.frobKerIdeal_eq_kerIdeal_relFrob | (intros; apply GlobalTheory.PDiv.frobKerIdeal_eq_kerIdeal_relFrob <;> assumption)
end _root_.GlobalTheory.T
