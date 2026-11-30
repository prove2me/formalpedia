-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_proof_d4f2fc96f83e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:06.630778+00:00
-- url     : https://prove2.me/submissions/404a6282-a818-4354-aff8-bc0b2113cba7

import Mathlib
import Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_ae.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedVOfGeneratedMod
import Theorems.hex_c8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_smul_quot_96a39a4110ff
import Theorems.hex_dc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_generatedV_of_generatedMod_6f43397cba69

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenerationOfH1GenAmple
theorem _root_.solution (hQ : QuotPartGraded.Statement) : GenerationOfH1GenAmple.Statement := by
  intro S _ K _ _ ι _ _ V N hV hH e
  have hann : V ≤ Module.annihilator (MRingOver S ι) (MRingOver S ι ⧸ V) := fun v hv =>
    Module.mem_annihilator.mpr fun m => by
      rw [GenerationOfH1GenAmple.smul_quot, Ideal.Quotient.eq_zero_iff_mem.mpr hv, zero_mul]
  obtain ⟨c₁, hc₁⟩ := hH (MRingOver S ι ⧸ V) (KH.quotPart S V) inferInstance (hQ S K ι V hV) hann e
  exact ⟨c₁, fun c hc => GenerationOfH1GenAmple.generatedV_of_generatedMod (hc₁ c hc).2⟩
end GenerationOfH1GenAmple
end GroundTheory.Heights₂.Heights.HilbertSamuel
