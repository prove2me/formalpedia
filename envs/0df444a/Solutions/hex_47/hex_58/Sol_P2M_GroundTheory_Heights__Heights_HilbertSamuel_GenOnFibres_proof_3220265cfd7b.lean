-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_proof_3220265cfd7b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:59.341418+00:00
-- url     : https://prove2.me/submissions/92dfa772-5e3f-418b-a6e4-46240c87f1ae

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_0c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_generatedV_idealOver_5520856d0059

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenOnFibres
theorem _root_.solution : GenOnFibres.Statement := by
  intro K _ _ ι _ _ Ω _ y a n w hw hg
  exact ⟨GenOnFibres.generatedV_idealOver ℚ hw hg,
    fun ℓ _ => GenOnFibres.generatedV_idealOver (ZMod ℓ) hw hg⟩
end GenOnFibres
end GroundTheory.Heights₂.Heights.HilbertSamuel
