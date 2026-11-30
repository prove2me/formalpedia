-- Prove2me | solution 1 for P2M_GlobalTheory_BddAlg_bdd_eval__a4aa512a0d1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:22:48.640766+00:00
-- url     : https://prove2.me/submissions/d53f9a1b-228a-4962-b6ae-2066075666b1

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_BddAlg_Le_add
import Theorems.hex_6c.hex_23.Thm_GlobalTheory_BddAlg_bdd_add
import Theorems.hex_34.hex_35.Thm_GlobalTheory_BddAlg_bdd_mul
import Theorems.hex_b4.hex_67.Thm_GlobalTheory_BddAlg_bdd_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
theorem _root_.solution {k ι : Type} [CommRing k] (φ : k →+* K) (a : ι → MvPowerSeries σ K)
    (A : MvPolynomial ι k) (ha : ∀ j, Bdd (a j)) :
    Bdd (MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries σ K).comp φ) a A) := by
  induction A using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂_C]; exact bdd_C _
  | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact bdd_add hp hq
  | mul_X p n hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact bdd_mul hp (ha n)
end GlobalTheory.BddAlg
