-- Prove2me | solution 2 for MassDataIdxCore.mulVec_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:36:08.291945+00:00
-- url     : https://prove2.me/submissions/ed80067b-b82e-42f3-80fa-ab5fe0cb916a

import Mathlib
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedCore
import Definitions.hex_4f.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondSplitTensorVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxCore
open Matrix
variable {K T : Type} [Field K] [CommRing T] [Algebra K T] (O : ValuationSubring K) {n : Type} [Fintype n]
  [DecidableEq n]
variable (θ : T ≃ₐ[K] K × K) (J : Matrix n n T) (P : GL n K)
theorem solution (M N : Matrix n n K) (j : n) : (M *ᵥ fun i => N i j) = fun i => (M * N) i j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
