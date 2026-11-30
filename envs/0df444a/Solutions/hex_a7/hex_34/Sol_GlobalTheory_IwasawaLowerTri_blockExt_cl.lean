-- Prove2me | solution 1 for GlobalTheory.IwasawaLowerTri.blockExt_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:23.026812+00:00
-- url     : https://prove2.me/submissions/177ae7b3-957d-40ac-8a0a-c7ee51208e6c

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnimodularMulLowerTriangularOfDetN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.IwasawaLowerTri
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F]
namespace GlobalTheory.IwasawaLowerTri
theorem _root_.solution {n : ℕ} (k : Matrix (Fin n) (Fin n) V) (a : Fin n) :
    blockExt V k a.castSucc (Fin.last n) = 0 := by
  simp [blockExt, Matrix.reindex_apply, Matrix.submatrix_apply]
end GlobalTheory.IwasawaLowerTri
