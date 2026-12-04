-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.RangeSh.mem_polyK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:59.191356+00:00
-- url     : https://prove2.me/submissions/e8ff14e9-37de-48e9-9f8a-c81a381baa3a

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_f4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastRest
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySignsHaarIsMulRightInvariant
import Definitions.hex_25.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial GlobalTheory.OpTrace
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.RangeSh
variable {n : ℕ}
namespace GlobalTheory.PsCo.Pc3.RangeSh
theorem _root_.solution {ε : Fin n → Bool} {d : ℕ} {F : KG ε → ℂ} :
    F ∈ polyK ε d ↔ ∃ P : Poly n, P.totalDegree ≤ d ∧ ∀ k, F k = ev (toMK k) P := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, (mem_restrictTotalDegree _ _ _).1 hP, fun _ => rfl⟩
  · rintro ⟨P, hP, h⟩
    refine Submodule.mem_map.2 ⟨P, (mem_restrictTotalDegree _ _ _).2 hP, ?_⟩
    funext k
    rw [h k]
    rfl
end GlobalTheory.PsCo.Pc3.RangeSh
