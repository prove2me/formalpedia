-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.chain_lattice_sizes_model_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:34.88241+00:00
-- url     : https://prove2.me/submissions/25f09c16-da54-47e2-851b-ac85ba74ace7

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
import Theorems.hex_8a.hex_7e.Thm_Formalism_LFunctionChainParameters_LChain2_ev_at
import Theorems.hex_0e.hex_55.Thm_Formalism_LFunctionChainParameters_LChain_ModelText_ev_rpow_le_exp
import Theorems.hex_9b.hex_c8.Thm_Formalism_LFunctionChainParameters_LChain_ModelText_family
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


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
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : Chain2aSizesModelEv := by
  intro ε h0 h1
  obtain ⟨x1, hx1⟩ := ModelText.family ε h0 h1
  have e1 := ModelText.ev_rpow_le_exp 24 ε h0
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, (4 : ℝ) ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 4
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1
    ((e1.and e2).and ((Filter.eventually_ge_atTop (48 : ℝ)).and (Filter.eventually_ge_atTop x1)))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hx0 x hx
  exact ev_at ε x h0 h1 f3 f2 f1 (hx1 x f4)
end Formalism.LFunctionChainParameters.LChain2
