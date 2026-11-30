-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeSecondWeights.sum_sgnB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:12.237953+00:00
-- url     : https://prove2.me/submissions/b906d0c3-0a6e-4ec9-99a6-651adfcce33d

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
import Theorems.hex_cf.hex_85.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_sum_sgn
import Theorems.hex_d1.hex_70.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_card_fst
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_card_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ConeSecondWeights
theorem _root_.solution (B : Finset (Fin n × Fin n)) (a : Fin n) :
    ∑ b, sgnB B a b = 2 * (rhoV n a - wtB B a) := by
  unfold sgnB
  rw [Finset.sum_sub_distrib, sum_sgn, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole]
  unfold wtB
  rw [card_fst, card_snd]
  ring
end GlobalTheory.CompanionTheory.ConeSecondWeights
