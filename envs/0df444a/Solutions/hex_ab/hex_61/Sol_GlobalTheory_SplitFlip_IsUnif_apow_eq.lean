-- Prove2me | solution 1 for GlobalTheory.SplitFlip.IsUnif.apow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:08.778788+00:00
-- url     : https://prove2.me/submissions/d1ce0268-d8d0-4f02-9496-7d0e5cfb1123

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_SplitWeil_nabs_uniformiser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
namespace GlobalTheory.SplitFlip
namespace IsUnif
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) (z : ℂ) : apow ϖ z = (resCard k : ℂ) ^ (-z) := by
  rw [apow, nabs_uniformiser hϖ.irreducible (x := ϖ) rfl, Complex.cpow_neg, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm),
    Complex.ofReal_natCast]
end IsUnif
end GlobalTheory.SplitFlip
