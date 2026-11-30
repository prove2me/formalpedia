-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.coll_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:42:13.053724+00:00
-- url     : https://prove2.me/submissions/884b8010-8854-49d4-998d-9ec6a06f4dd0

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
import Theorems.hex_96.hex_a1.Thm_Formalism_LFunctionChainParameters_LChain2_ranks_of_places
import Theorems.hex_82.hex_32.Thm_Formalism_LFunctionChainParameters_LChain2_coll_place
import Theorems.hex_b7.hex_da.Thm_Formalism_LFunctionChainParameters_LChain2_coll_du
import Theorems.hex_b9.hex_77.Thm_Formalism_LFunctionChainParameters_LChain_ModelText_h18
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg
import Theorems.hex_41.hex_28.Thm_Formalism_LFunctionChainParameters_UnitWeightPartition_deficit_bounds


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
open Formalism.LFunctionChainParameters.ProjectiveLineModels (stdLat inclMat)
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
variable (v : InfinitePlace K) (m f T Mw : ℕ) (hb gG gE : ℝ)
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution (bb sg : ℝ) (hm : 1 ≤ m) (hf : 1 ≤ f) (hTp : T.Prime) (hT4 : 4 * f ≤ T) (hbb : 2 ≤ bb ^ 2)
    (hsmall : 4 * (f : ℝ) / (T : ℝ) * bb ^ 2 + dT f T ≤ 1) (hMpos : 0 < Mw) (hsg : 0 < sg)
    (h18 : 18 * (f : ℝ) / sg ^ 2 ≤ (T : ℝ)) :
    (collFam K v m f T Mw hb gG gE).del ≤ 1 / 4 ∧
      5 * sg + 3 * Real.sqrt (collFam K v m f T Mw hb gG gE).deF ≤ 6 * sg ∧
      2 * (collFam K v m f T Mw hb gG gE).e0 ≤ 0 := by
  have hT : 4 ≤ T := by omega
  have hTr : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  set F := collFam K v m f T Mw hb gG gE with hF
  have hPl : F.PlaceHyp f bb := coll_place K v m f T Mw hb gG gE bb hm hf hTp (by omega) hT4 hsmall
  have hdupos : ∀ u, 0 < F.du u := coll_du K v m f T Mw hb gG gE hT
  have hrk := ranks_of_places (Fin Mw) F _ _ hf hbb hdupos hPl
  have hdM0 : 0 < F.dM ⟨0, hMpos⟩ := lt_of_lt_of_le (hdupos _) (hrk ⟨0, hMpos⟩).2
  have hde : 1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ ≤ 2 * (f : ℝ) / (T : ℝ) :=
    (UnitWeightPartition.deficit_bounds _ (T : ℝ) _ _ hdM0 (by linarith)
      ((hPl.2.2.2.2.2 ⟨0, hMpos⟩).2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hdel : F.del = 1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ := rfl
  have hdeF : F.deF = 1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ := by
    have h1 : MatrixLatticeEstimates.RsG F.ι = (Mw : ℝ) * F.du ⟨0, hMpos⟩ := by
      show ∑ _u : Fin Mw, F.du ⟨0, hMpos⟩ = _
      simp
    have h2 : MatrixLatticeEstimates.RsG F.ιf = (Mw : ℝ) * F.dM ⟨0, hMpos⟩ := by
      show ∑ _u : Fin Mw, F.dM ⟨0, hMpos⟩ = _
      simp
    have h3 : (Mw : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    unfold Fam.deF
    rw [h1, h2, mul_div_mul_left _ _ h3]
  have hsmallde : 2 * (f : ℝ) / (T : ℝ) ≤ (sg / 3) ^ 2 := by
    have hsq : 0 < sg ^ 2 := by positivity
    rw [div_le_iff₀ hsq] at h18
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hdel]
    have h1 : 3 / 4 ≤ F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩ := by
      rw [le_div_iff₀ hdM0]; exact (hrk ⟨0, hMpos⟩).1
    linarith
  · have h1 : Real.sqrt F.deF ≤ sg / 3 := by
      rw [hdeF]
      calc Real.sqrt (1 - F.du ⟨0, hMpos⟩ / F.dM ⟨0, hMpos⟩) ≤ Real.sqrt ((sg / 3) ^ 2) :=
            Real.sqrt_le_sqrt (le_trans hde hsmallde)
        _ = sg / 3 := Real.sqrt_sq (by positivity)
    linarith
  · show 2 * (0 : ℝ) ≤ 0
    norm_num
end Formalism.LFunctionChainParameters.LChain2
