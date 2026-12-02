-- Prove2me | solution 1 for LateralTheory.E.TruncPf.Trunc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:35:16.278035+00:00
-- url     : https://prove2.me/submissions/cd0c4760-d4ae-4995-a02a-539e9c1bd9c2

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Theorems.hex_a5.hex_2a.Thm_LateralTheory_E_TruncPf_relK_of_isZero
import Theorems.hex_d2.hex_ef.Thm_LateralTheory_E_TruncPf_relK_of_square
import Theorems.hex_e8.hex_11.Thm_LateralTheory_E_TruncPf_piece_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open CochainComplex.HomComplex
open LateralTheory.E.TruncPf
namespace LateralTheory.E.TruncPf
theorem _root_.solution (hB : TruncBij) (hD : TruncData) : LateralTheory.E.FiltPf.Trunc := by
  intro R _ F K L f n hz
  obtain ⟨P, K', L', f', g, h, hb, w, hiso, hzero⟩ := hD R f n hz
  refine ⟨P, K', L', f', hb, fun hp p => ?_, relK_of_square R F f f' g h w n
    (hB R F g n fun q hq => (hiso q hq).1) (hB R F h n fun q hq => (hiso q hq).2)⟩
  by_cases hq : -(n + 1) ≤ -(p : ℤ)
  · exact piece_transfer R F f f' g h w n p (hiso _ hq).1 (hiso _ hq).2 (hp p)
  · exact relK_of_isZero R F _ n
      (Functor.map_isZero _ (hzero _ (by omega)).1) (Functor.map_isZero _ (hzero _ (by omega)).2)
end LateralTheory.E.TruncPf
