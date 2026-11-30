-- Prove2me | solution 1 for GlobalTheory.CompactDualExists.nonempty_cdHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:23:26.154425+00:00
-- url     : https://prove2.me/submissions/f44e43c2-f1c5-4781-8057-3b94c760874d

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPosFiniteDensityOfAlmostTranslationInvaria
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_CompactDualExists_exists_omegaDensity
import Theorems.hex_47.hex_a1.Thm_GlobalTheory_CompactDualExists_exists_haar_of_density
import Theorems.hex_4d.hex_35.Thm_GlobalTheory_CompactDualExists_exists_prob_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompactDualExists
namespace GlobalTheory.CompactDualExists
theorem _root_.solution : Nonempty CDHaar := by
  choose p hp hp1 using exists_prob_haar
  choose c hc0 hct hc using fun N => haveI := hp N; exists_omegaDensity (p N)
  choose q hq hqc using fun P Q => exists_haar_of_density P Q (c (P + Q)) (hc0 _) (hct _)
  let cd : ∀ P Q : ℕ, Measure (UpqT P Q) := fun P Q =>
    match Q with
    | 0 => p P
    | Q + 1 => q P (Q + 1)
  refine ⟨⟨cd, fun P Q => ?_, hp1, fun P Q => ⟨c (P + Q), hc0 _, hct _, ?_, hc _⟩⟩⟩
  · cases Q with
    | zero => exact hp P
    | succ Q => exact hq P (Q + 1)
  · cases Q with
    | zero => exact hc P
    | succ Q => exact hqc P (Q + 1)
end GlobalTheory.CompactDualExists
