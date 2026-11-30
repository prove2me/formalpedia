-- Prove2me | solution 1 for GlobalTheory.BesselPairing.integrable_inner_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:53:55.665155+00:00
-- url     : https://prove2.me/submissions/5a41e131-d925-43ed-8f08-ef8c283bc838

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBoundStatement
import Definitions.hex_1c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompareStatement
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorBesselTransferStatement
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransfer
import Theorems.hex_79.hex_cf.Thm_GlobalTheory_BesselOrth_integrable_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselPairing
namespace GlobalTheory.BesselPairing
theorem _root_.solution {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
end GlobalTheory.BesselPairing
