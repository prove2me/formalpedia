-- Prove2me | solution 1 for P2M_GlobalTheory_ConvSer_csub_eval__of_bdd_1d0312a333f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:16:48.423302+00:00
-- url     : https://prove2.me/submissions/9fdead64-dc12-4055-a248-af9ae8541bcc

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBoundsStatement
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
import Definitions.hex_ee.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstIsRingHomOnBounded
import Theorems.hex_53.hex_de.Thm_GlobalTheory_ConvSer_csub_add_of_bdd
import Theorems.hex_4f.hex_6e.Thm_GlobalTheory_ConvSer_csub_mul_of_bdd
import Theorems.hex_a6.hex_b7.Thm_GlobalTheory_ConvSer_csub_C
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_BddAlg_Le_add
import Theorems.hex_10.hex_c9.Thm_GlobalTheory_T_mvPowerSeries_integral_bounded_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {σ τ : Type}
  [Fintype σ] {s : σ → MvPowerSeries τ K}
namespace GlobalTheory.ConvSer
theorem _root_.solution (hs : ∀ i, Small (s i)) {k ι : Type} [CommRing k] (φ : k →+* K)
    (a : ι → MvPowerSeries σ K) (A : MvPolynomial ι k) (ha : ∀ j, Bdd (a j)) :
    csub s (MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries σ K).comp φ) a A) =
      MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries τ K).comp φ)
        (fun j => csub s (a j)) A := by
  have hb := fun B => (GlobalTheory.T.mvPowerSeries_integral_bounded_closure K σ).2.2.2.2.2.2.2.2.1 k ι φ a B ha
  induction A using MvPolynomial.induction_on with
  | C c => simp [csub_C]
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, csub_add_of_bdd hs (hb p) (hb q), hp, hq]
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
      csub_mul_of_bdd hs (hb p) (ha j), hp]
end GlobalTheory.ConvSer
