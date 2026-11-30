-- Prove2me | solution 1 for GlobalTheory.T.residue_multiset_eq_of_shifted_series_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:03:00.713657+00:00
-- url     : https://prove2.me/submissions/e30eb15a-17f1-47a2-b8e4-d60c38aa1a0f

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResidueMultisetEqOfShiftedSeriesEq
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_7b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResidueMultisetEqOfShiftedSeriesEqStatement
import Theorems.hex_5a.hex_d7.Thm_GlobalTheory_Alc_multiset_eq_of_series_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] (N : ℕ) (l l' : Fin N → ℕ), (∏ i, (1 - PowerSeries.C ((l i : k) + 1) * PowerSeries.X)) * ∏ i, (1 - PowerSeries.C (l' i : k) * PowerSeries.X) = (∏ i, (1 - PowerSeries.C ((l' i : k) + 1) * PowerSeries.X)) * ∏ i, (1 - PowerSeries.C (l i : k) * PowerSeries.X) → ∀ x : ZMod p, (Finset.univ.filter fun i => (l i : ZMod p) = x).card = (Finset.univ.filter fun i => (l' i : ZMod p) = x).card := by
  first | exact @GlobalTheory.Alc.multiset_eq_of_series_eq | exact GlobalTheory.Alc.multiset_eq_of_series_eq | (intros; apply GlobalTheory.Alc.multiset_eq_of_series_eq <;> assumption)
end _root_.GlobalTheory.T
