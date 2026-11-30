-- Prove2me | solution 1 for GlobalTheory.IndexTranspose.idx_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:09:47.921414+00:00
-- url     : https://prove2.me/submissions/95a7e516-4456-4624-9c16-258542d8a643

import Mathlib
import Definitions.hex_98.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqMulDiagonal
import Definitions.hex_fb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexStandardLatticeTransposeInvDvr
import Theorems.hex_0f.hex_3e.Thm_GlobalTheory_IndexTranspose_latOf_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.IndexTranspose
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
namespace GlobalTheory.IndexTranspose
theorem _root_.solution (A U : Matrix (Fin r) (Fin r) K) (hU : latOf O U = stdLat O K r) :
    idx O (A * U) = idx O A := by
  unfold idx
  rw [latOf_mul, hU]
  rfl
end GlobalTheory.IndexTranspose
