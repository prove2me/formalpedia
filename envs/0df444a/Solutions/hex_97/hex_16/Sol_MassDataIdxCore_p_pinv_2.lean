-- Prove2me | solution 2 for MassDataIdxCore.p_pinv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:08.316041+00:00
-- url     : https://prove2.me/submissions/4471ff93-948c-4055-9820-6d7ecef9bce3

import Mathlib
import Definitions.hex_5b.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondSplitSmul
import Definitions.hex_6f.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_KerBack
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
  [DecidableEq n] {θ : T ≃ₐ[K] K × K} {s : T →+* T} (hs : ∀ t, θ (s t) = (θ t).swap) (J : Matrix n n T)
  (P : GL n K)
theorem solution : (P : Matrix n n K) * ((P⁻¹ : GL n K) : Matrix n n K) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
