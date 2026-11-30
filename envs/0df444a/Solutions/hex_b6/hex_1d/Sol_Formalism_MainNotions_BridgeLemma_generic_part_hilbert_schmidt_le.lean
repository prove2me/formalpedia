-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.generic_part_hilbert_schmidt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:20.56835+00:00
-- url     : https://prove2.me/submissions/b67c4062-b95d-4c61-a7ee-0353b98fc132

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_df.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_generic_pairs_tsum_split
import Theorems.hex_a2.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_generic_loop_sum_bound
import Theorems.hex_42.hex_ff.Thm_Formalism_MainNotions_BridgeLemma_one_le_typed_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (c : ℝ) (h2a : c2aG D) (hB : LoopPairSumBound D u u' c)
    (hs : Summable (fun p : D.s.Pair u u' => ‖D.s.pval p‖))
    (h3 : ∀ p : D.s.Pair u u', D.s.Gterm (D.s.pfst p) ≠ 0 → D.s.Gterm (D.s.psnd p) ≠ 0 → 1 ≤ D.s.s0 p) :
    hsNormSq (KOf D.s u u' (famG D.s)) ≤
      f3 D * (Real.exp (-(c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar) +
      f3 D * gaG D * (∑' p : scalG D u u', D.s.pval p.1).re := by
  have hG : ∀ t ∈ famG D.s (u := u) (u' := u'), D.s.Gterm t ≠ 0 := fun t ht => ht.2.1
  have h1 := h2a u u' (famG D.s) (Or.inl rfl) hG (hs.subtype _)
  rw [generic_pairs_tsum_split D u u' hs h3, Complex.add_re, mul_add] at h1
  have h4 := generic_loop_sum_bound D u u' c hB hs
  have hf := one_le_typed_factor D
  have h5 : f3 D * gaG D * (∑' p : genericLoopPairs D u u', D.s.pval p.1).re ≤
      f3 D * (Real.exp (-(c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith
end Formalism.MainNotions.BridgeLemma
