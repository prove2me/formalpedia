-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieProj.idem_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:18:02.428511+00:00
-- url     : https://prove2.me/submissions/7831be4f-190a-4ef7-8112-5911664a4b87

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj
namespace GlobalTheory.UPel.HT.LieProj
theorem _root_.solution {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ} (h : P * P = P) (ht : P.trace = 0) : P = 0 := by
  have hPid : IsIdempotentElem (Matrix.toLinAlgEquiv' P) := (show IsIdempotentElem P from h).map _
  have hPtr : LinearMap.trace ℂ (Fin g → ℂ) (Matrix.toLinAlgEquiv' P) = 0 := by
    show LinearMap.trace ℂ (Fin g → ℂ) (Matrix.toLin' P) = 0
    rw [Matrix.trace_toLin'_eq, ht]
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (e := Matrix.toLinAlgEquiv' P) hPid hPtr
  exact (map_eq_zero_iff _ (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin g)).injective).mp this
end GlobalTheory.UPel.HT.LieProj
