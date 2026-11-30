-- Prove2me | solution 1 for GlobalTheory.LoopC.TermsOver.frB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:21.909267+00:00
-- url     : https://prove2.me/submissions/f7945489-1faf-40e9-91c1-dafa2105f635

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSqStatement
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBoundStatement
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSqStatement
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.TermsOver
namespace GlobalTheory.LoopC.TermsOver
theorem _root_.solution (D : D7) (s : ℕ) (N De Q Hh : ℝ) (hN0 : 0 ≤ N) (hDe : 1 ≤ De) (hQ0 : 0 ≤ Q) (hH : 1 ≤ Hh)
    (hN : N ^ 2 ≤ Hh) (hD : De ≤ Hh ^ 3) (hQ : Q ≤ Hh ^ 2) :
    frB D s N De Q ≤ N ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) *
      Hh ^ (9 * s + 9 * s * D.R.rS + 16 * D.R.rS ^ 2) := by
  have hH0 : 0 ≤ Hh := le_trans zero_le_one hH
  have hDe0 : 0 ≤ De := le_trans zero_le_one hDe

  have h9 : De ^ 2 * N ^ 2 * Q ≤ Hh ^ 9 := by
    have hD2 : De ^ 2 ≤ Hh ^ 6 := by
      calc De ^ 2 ≤ (Hh ^ 3) ^ 2 := pow_le_pow_left₀ hDe0 hD 2
        _ = Hh ^ 6 := by ring
    calc De ^ 2 * N ^ 2 * Q ≤ Hh ^ 6 * Hh * Hh ^ 2 :=
          mul_le_mul (mul_le_mul hD2 hN (by positivity) (by positivity)) hQ hQ0 (by positivity)
      _ = Hh ^ 9 := by ring
  have hA : (De ^ 2 * N ^ 2 * Q) ^ (s + s * D.R.rS) ≤ (Hh ^ 9) ^ (s + s * D.R.rS) :=
    pow_le_pow_left₀ (by positivity) h9 _
  have hB : Q ^ (2 * D.R.rS ^ 2) ≤ Hh ^ (16 * D.R.rS ^ 2) :=
    calc Q ^ (2 * D.R.rS ^ 2) ≤ (Hh ^ 2) ^ (2 * D.R.rS ^ 2) := pow_le_pow_left₀ hQ0 hQ _
      _ = Hh ^ (4 * D.R.rS ^ 2) := by rw [← pow_mul]; ring_nf
      _ ≤ Hh ^ (16 * D.R.rS ^ 2) := pow_le_pow_right₀ hH (by omega)
  have hsplit : Hh ^ (9 * s + 9 * s * D.R.rS + 16 * D.R.rS ^ 2) =
      (Hh ^ 9) ^ (s + s * D.R.rS) * Hh ^ (16 * D.R.rS ^ 2) := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  unfold frB fixB
  rw [hsplit]
  have hpos : 0 ≤ N ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) := by positivity
  calc N ^ (2 * D.R.rS) * De ^ D.R.rS *
        (9 ^ (s * D.R.f) * (De ^ 2 * N ^ 2 * Q) ^ (s + s * D.R.rS) * Q ^ (2 * D.R.rS ^ 2))
      = N ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) *
        ((De ^ 2 * N ^ 2 * Q) ^ (s + s * D.R.rS) * Q ^ (2 * D.R.rS ^ 2)) := by ring
    _ ≤ N ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) *
        ((Hh ^ 9) ^ (s + s * D.R.rS) * Hh ^ (16 * D.R.rS ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB (by positivity) (by positivity)) hpos
end GlobalTheory.LoopC.TermsOver
