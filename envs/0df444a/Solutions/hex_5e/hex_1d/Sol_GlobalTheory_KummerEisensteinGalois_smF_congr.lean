-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.smF_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:44.662903+00:00
-- url     : https://prove2.me/submissions/7876a0b3-e95e-4f14-bf87-4a7e015c27cf

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_63.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZpowCongrOfModEq
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece
import Theorems.hex_04.hex_f4.Thm_GlobalTheory_KummerEisensteinGalois_eisF_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution {K : Type} [Field K] [CharZero K] (c : ℤ) (j M : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (a₁ a₂ a₂' : ℤ) (h : a₂ ≡ a₂' [ZMOD M]) (n : ℕ) :
    smF c j M ζ a₁ a₂ n = smF c j M ζ a₁ a₂' n := by
  simp only [smF, eisF_congr j M ζ hζ hM a₁ a₂ a₂' h, eisF_congr j M ζ hζ hM _ _ _ (h.mul_left c)]
end GlobalTheory.KummerEisensteinGalois
