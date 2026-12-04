-- Prove2me | solution 1 for GlobalTheory.DensitySplit.hasDirichletDensity_one_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:04:22.962161+00:00
-- url     : https://prove2.me/submissions/b99a4a9d-9593-45a5-952d-45f79ab0601d

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7d.hex_11.Thm_GroundTheory_Global_primeIdealZetaSum_mono
import Theorems.hex_1c.hex_7f.Thm_GroundTheory_Global_tendsto_primeIdealZetaSum_univ_atTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global
namespace GlobalTheory.DensitySplit
theorem _root_.solution {K : Type} [Field K] [NumberField K]
    {A B : Set (HeightOneSpectrum (𝓞 K))} (hAB : A ⊆ B) (hA : A.HasDirichletDensity 1) :
    B.HasDirichletDensity 1 := by
  unfold NumberField.Set.HasDirichletDensity at hA ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact div_le_div_of_nonneg_right (primeIdealZetaSum_mono hAB hs)
      (Set.primeIdealZetaSum_nonneg _ s)
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_primeIdealZetaSum_univ_atTop K).eventually_gt_atTop 0] with s (hs : 1 < s) hpos
    exact div_le_one_of_le₀ (primeIdealZetaSum_mono (subset_univ B) hs) hpos.le
end GlobalTheory.DensitySplit
