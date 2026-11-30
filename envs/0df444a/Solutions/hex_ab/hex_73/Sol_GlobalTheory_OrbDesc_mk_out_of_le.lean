-- Prove2me | solution 1 for GlobalTheory.OrbDesc.mk_out_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:41.292132+00:00
-- url     : https://prove2.me/submissions/e0f6b292-3401-4dc3-8e2a-6dd91f41f330

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_50.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelUniformisedGeometricFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc
variable {H : Type} [Group H]
namespace GlobalTheory.OrbDesc
theorem _root_.solution {T P L : Subgroup H} (hTP : T ≤ P) (x : H) :
    DoubleCoset.mk P L (Quotient.out (DoubleCoset.mk T L x)) = DoubleCoset.mk P L x := by
  obtain ⟨t, l, ht, hl, h⟩ := DoubleCoset.mk_out_eq_mul T L x
  rw [h, DoubleCoset.eq]
  exact ⟨t⁻¹, P.inv_mem (hTP ht), l⁻¹, L.inv_mem hl, by group⟩
end GlobalTheory.OrbDesc
