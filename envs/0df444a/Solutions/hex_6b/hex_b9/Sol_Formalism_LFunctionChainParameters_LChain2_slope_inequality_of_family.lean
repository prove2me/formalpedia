-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.slope_inequality_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:15:27.95608+00:00
-- url     : https://prove2.me/submissions/0b615d85-dc78-4f2e-8441-963cd5f7330e

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_2d.hex_57.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_function_slope_transfer
import Theorems.hex_f8.hex_cb.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_function_transfer
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
variable [∀ u0, Nonempty (W u0)]
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : SlopeIneqOfFam (H := H) (W := W) (m := m) := by
  intro G cHH D ell N TT T2 a w Fm hL hdu
  refine (LatticeToWeightTransfer.function_transfer _).2 fun u0 hSide => ?_
  obtain ⟨hG, hγ, hBV, hV, hD, hsg, hsg20, hR, h0, h0', h1, he0, hse, hS⟩ := hL u0
  have hRpos : 0 < MatrixLatticeEstimates.RsG (Fm u0).ιf := lt_of_lt_of_le (div_pos hD hsg) hR
  have hRle : MatrixLatticeEstimates.RsG (Fm u0).ι ≤ MatrixLatticeEstimates.RsG (Fm u0).ιf := Finset.sum_le_sum fun u _ => (hdu u0 u).2
  have hRge : 3 / 4 * MatrixLatticeEstimates.RsG (Fm u0).ιf ≤ MatrixLatticeEstimates.RsG (Fm u0).ι := by
    unfold MatrixLatticeEstimates.RsG
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => (hdu u0 u).1
  have hde4 : (Fm u0).deF ≤ 1 / 4 := by
    unfold Fam.deF
    have : 3 / 4 ≤ MatrixLatticeEstimates.RsG (Fm u0).ι / MatrixLatticeEstimates.RsG (Fm u0).ιf := by
      rw [le_div_iff₀ hRpos]; exact hRge
    linarith
  have hde0 : 0 ≤ (Fm u0).deF := by
    unfold Fam.deF
    rw [sub_nonneg, div_le_one hRpos]
    exact hRle
  have hcor : ∑ i, ((Fintype.card ((Fm u0).ιf i) : ℝ) - (Fintype.card ((Fm u0).ι i) : ℝ))
      ≤ (Fm u0).deF * MatrixLatticeEstimates.RsG (Fm u0).ιf := by
    unfold Fam.deF
    rw [Finset.sum_sub_distrib, sub_mul, one_mul, div_mul_cancel₀ _ hRpos.ne']
    exact le_refl _
  exact LatticeToWeightTransfer.function_slope_transfer _ u0 (Fm u0).K (Fm u0).Wd (Fm u0).κ (Fm u0).κ₁ (Fm u0).V (Fm u0).ι (Fm u0).b'
    (Fm u0).X' (Fm u0).cc (Fm u0).b (Fm u0).X (Fm u0).N' (Fm u0).B (Fm u0).v (Fm u0).Y (Fm u0).Y'
    (Fm u0).Ball (Fm u0).γ (Fm u0).ιf (Fm u0).Bf (Fm u0).Vr (Fm u0).Dstar (sgX G cHH) (Fm u0).η0
    (Fm u0).η1 (Fm u0).e0 (Fm u0).deF
    ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩, hG, hγ, hBV, hV, hD, hsg, hsg20, hR, h0, h0',
      h1, he0, hse, hde0, hde4, hcor, hS, rfl, rfl⟩ hSide
end Formalism.LFunctionChainParameters.LChain2
