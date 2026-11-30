-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_first_key_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:05.7972+00:00
-- url     : https://prove2.me/submissions/63250e97-964b-46cb-9aba-d01465a7ba83

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_97.hex_ca.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_det_map
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_primal_top_variable
import Theorems.hex_90.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_even_normal_variable
import Theorems.hex_d5.hex_4c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_congr
import Theorems.hex_c1.hex_e2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_alg_hom_minor_matrix_det
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (Fr : Frames n' r) (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')}
    (hg : IsGLW g) (hn : Even n') (s : ℤ) (hs : Even s) (hA : RowsEvenTopsBefore Fr s) (c : Fin k) (hc : r ≤ c.val) :
    subst p n' O w n' r g (firstKeyMinor p O Fr hrk g s c) = MvPolynomial.map (algebraMap O (KK O))
      (Formalism.CountingSumsFrames.borderedMatrix r (fun i => X (posOf n' s, Fin.castLE hrk i)) (C w * X (posOf n' s, c)) (topPairingMatrix p O Fr hrk s)
        (fun l => (C w * X (posOf n' (Arow Fr s l.val), c)) ^ rowPowerExponent p Fr s l.val)).det := by
  unfold firstKeyMinor
  rw [alg_hom_minor_matrix_det, keyMatrix_det_map]
  refine congrArg Matrix.det (keyMatrix_congr (funext fun i => ?_) ?_ (Matrix.ext fun l i => ?_) (funext fun l => ?_))
  · rw [substitute_primal_top_variable w hrk hg hn s hs, MvPolynomial.map_X]
  · rw [substitute_even_normal_variable w hg hn s hs c hc, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  · show subst p n' O w n' r g (xg p n' O n' g (Arow Fr s l.val) (Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val) =
      MvPolynomial.map (algebraMap O (KK O)) (X (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val)
    rw [map_pow, map_pow, substitute_primal_top_variable w hrk hg hn _ (hA l.val l.isLt).1, MvPolynomial.map_X]
  · rw [map_pow, map_pow, substitute_even_normal_variable w hg hn _ (hA l.val l.isLt).1 c hc, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
