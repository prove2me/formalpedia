-- Prove2me | solution 1 for GlobalTheory.Mom.Ex.minor_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:56.507053+00:00
-- url     : https://prove2.me/submissions/ebc363cc-b253-4d8d-813d-2c367e0d0953

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] subsingleton_idx_top
namespace GlobalTheory.Mom.Ex
theorem _root_.solution (M : Mat k r) (I : Idx k r (2 * r + k + 1)) : minorIJ M I I = M.det := by
  have hb : Function.Bijective (I.1.orderEmbOfFin I.2) :=
    (Finite.injective_iff_bijective).1 (I.1.orderEmbOfFin I.2).injective
  exact Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hb) M
end GlobalTheory.Mom.Ex
