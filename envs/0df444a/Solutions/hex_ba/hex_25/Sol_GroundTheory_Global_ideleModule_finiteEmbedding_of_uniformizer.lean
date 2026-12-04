-- Prove2me | solution 1 for GroundTheory.Global.ideleModule_finiteEmbedding_of_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:36.447171+00:00
-- url     : https://prove2.me/submissions/b5d54d6f-5273-4c32-a85d-3196631edad4

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_78.hex_b4.Thm_GroundTheory_Global_norm_uniformizer
import Theorems.hex_26.hex_ee.Thm_GroundTheory_Global_IdeleGroup_ideleModule_finiteEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)}
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    (ideleModule K (finiteEmbedding v π) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  rw [ideleModule_finiteEmbedding, norm_uniformizer hπ]
end GroundTheory.Global
