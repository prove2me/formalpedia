-- Prove2me | solution 1 for GlobalTheory.Mem.PeriodTie.quartic_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:41.498186+00:00
-- url     : https://prove2.me/submissions/b9fbfd5e-75da-463b-a836-8e2af69d48b2

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint
namespace GlobalTheory.Mem.PeriodTie
theorem _root_.solution {A B C x y z w : ℂ} (hx : 3 * x ^ 4 - A * x ^ 2 - B * x - C = 0)
    (hy : 3 * y ^ 4 - A * y ^ 2 - B * y - C = 0) (hz : 3 * z ^ 4 - A * z ^ 2 - B * z - C = 0)
    (hw : 3 * w ^ 4 - A * w ^ 2 - B * w - C = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : z + w = -(x + y) := by
  have k : ∀ u, 3 * u ^ 4 - A * u ^ 2 - B * u - C = 0 → x ≠ u →
      3 * (x ^ 3 + x ^ 2 * u + x * u ^ 2 + u ^ 3) - A * (x + u) - B = 0 := fun u hu h =>
    mul_left_cancel₀ (sub_ne_zero.2 h) (by linear_combination hx - hu)
  have k' : ∀ u, 3 * u ^ 4 - A * u ^ 2 - B * u - C = 0 → x ≠ u → y ≠ u →
      3 * (x ^ 2 + x * (y + u) + (y ^ 2 + y * u + u ^ 2)) - A = 0 := fun u hu h h' =>
    mul_left_cancel₀ (sub_ne_zero.2 h') (by linear_combination k y hy hxy - k u hu h)
  exact mul_left_cancel₀ (sub_ne_zero.2 hzw) (by linear_combination (k' z hz hxz hyz - k' w hw hxw hyw) / 3)
end GlobalTheory.Mem.PeriodTie
