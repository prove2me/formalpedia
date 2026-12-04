-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.height_bound_of_word_slopes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:48:51.36332+00:00
-- url     : https://prove2.me/submissions/0bd54c18-01ed-4d12-b0a7-703f9e4dc888

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Z : DivX D) (Csz CH : ℝ)
    (hr : ∀ u, 0 < (D.div.Nu u).rank)
    (h : ∀ u, (D.div.Nu u).mu - hExpl6 D L Z Csz u + D.div.RR.muMax ≤ L.sc.x ^ CH * L.sc.b) :
    Formalism.MainNotions.LocalQuadraticParts.FrameNumberBound D L Z Csz CH := by
  classical
  have hRpos : (0 : ℝ) < (Rsum D.div.Nu : ℝ) := by
    have h0 : 0 < Rsum D.div.Nu := by
      unfold Rsum
      exact lt_of_lt_of_le (hr D.u₀)
        (Finset.single_le_sum (f := fun u => dU D.div.Nu u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ D.u₀))
    exact_mod_cast h0
  have hsum : (∑ u, (dU D.div.Nu u : ℝ) * ((D.div.Nu u).mu - hExpl6 D L Z Csz u)) ≤
      (∑ u, (dU D.div.Nu u : ℝ)) * (L.sc.x ^ CH * L.sc.b - D.div.RR.muMax) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (by linarith [h u]) (Nat.cast_nonneg _)
  have hR : (∑ u, (dU D.div.Nu u : ℝ)) = (Rsum D.div.Nu : ℝ) := by
    unfold Rsum; push_cast; rfl
  have hs : sFrame D.div.Nu (hExpl6 D L Z Csz) ≤ L.sc.x ^ CH * L.sc.b - D.div.RR.muMax := by
    unfold sFrame
    rw [div_le_iff₀ hRpos]
    rw [hR] at hsum
    linarith
  unfold Formalism.MainNotions.LocalQuadraticParts.FrameNumberBound Formalism.MainNotions.LocalQuadraticParts.sExpl
  linarith
end Formalism.MainNotions.DIV.Proofs
