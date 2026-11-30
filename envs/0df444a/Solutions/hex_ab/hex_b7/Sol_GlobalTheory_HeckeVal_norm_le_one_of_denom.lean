-- Prove2me | solution 1 for GlobalTheory.HeckeVal.norm_le_one_of_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:49:20.794908+00:00
-- url     : https://prove2.me/submissions/8b89a393-676c-4176-8fab-22a2079c8754

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_HeckeVal_norm_natCast_eq_one
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_HeckeVal_norm_le_one_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
namespace GlobalTheory.HeckeVal
theorem _root_.solution {E : Type} [Field E] {p : ℕ} [Fact p.Prime] (ψ : E →+* ℂ_[p]) {M : ℕ}
    (hM : M.Coprime p) {b : E} (hb : IsIntegral ℤ ((M : E) * b)) : ‖ψ b‖ ≤ 1 := by
  have h' := norm_le_one_of_isIntegral (map_isIntegral_int ψ hb)
  rwa [map_mul, map_natCast, norm_mul, norm_natCast_eq_one hM, one_mul] at h'
end GlobalTheory.HeckeVal
