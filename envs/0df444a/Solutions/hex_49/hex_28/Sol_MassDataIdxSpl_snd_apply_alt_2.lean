-- Prove2me | solution 2 for MassDataIdxSpl.snd_apply_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:46.483935+00:00
-- url     : https://prove2.me/submissions/6805655e-a2b3-454f-a32b-c61614e27ad4

import Mathlib
import Definitions.hex_98.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FstMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSpl
variable {K T : Type} [Field K] [CommRing T] [Algebra K T] (θ : T ≃ₐ[K] K × K) {n : Type}
theorem solution (v : n → T) (i : n) : pr2 θ v i = (θ (v i)).2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
