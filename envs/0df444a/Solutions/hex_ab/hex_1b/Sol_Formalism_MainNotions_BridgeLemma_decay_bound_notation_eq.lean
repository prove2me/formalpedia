-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.decay_bound_notation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:42.517636+00:00
-- url     : https://prove2.me/submissions/e8908ae2-f802-4aa1-9803-258b2b5832b3

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_cb.hex_45.Thm_Formalism_MainNotions_BridgeLemma_hilbert_schmidt_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {n : ℕ} (q : ℕ) (h : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    decBound q h Y = Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp h q (Real.sqrt (Formalism.REAL.hs Y)))) := by
  unfold decBound Formalism.HermitianLatticeCounting.S7.decExp
  rw [Real.sq_sqrt (hilbert_schmidt_nonneg Y)]
  congr 1
  ring
end Formalism.MainNotions.BridgeLemma
