-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.v_eq_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:17.298872+00:00
-- url     : https://prove2.me/submissions/66a16e06-1838-4e8f-ada9-e46f9656110f

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.Smith
theorem _root_.solution {y : L} (hy : y ≠ 0) :
    Valued.v y = ((Multiplicative.ofAdd (-Formalism.UG.ordL y) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have h : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  unfold Formalism.UG.ordL
  rw [dif_neg h, neg_neg, ofAdd_toAdd, WithZero.coe_unzero]
end GlobalTheory.Hk3.Smith
