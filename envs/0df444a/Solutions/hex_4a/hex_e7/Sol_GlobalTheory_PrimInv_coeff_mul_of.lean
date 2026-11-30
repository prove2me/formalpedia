-- Prove2me | solution 1 for GlobalTheory.PrimInv.coeff_mul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:00:17.533888+00:00
-- url     : https://prove2.me/submissions/22257585-15f9-48d9-a1f3-8c3c998b8bc8

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.PrimInv
theorem _root_.solution (Y Z : HahnSeries ℚ Ω) (p q s : Ω → Prop) (h0 : s 0)
    (hadd : ∀ a b, s a → s b → s (a + b)) (hY : ∀ r, p (Y.coeff r)) (hZ : ∀ r, q (Z.coeff r))
    (hm : ∀ a b, p a → q b → s (a * b)) (r : ℚ) : s ((Y * Z).coeff r) := by
  rw [HahnSeries.coeff_mul]
  exact Finset.sum_induction _ s hadd h0 (fun ij _ => hm _ _ (hY _) (hZ _))
end GlobalTheory.PrimInv
