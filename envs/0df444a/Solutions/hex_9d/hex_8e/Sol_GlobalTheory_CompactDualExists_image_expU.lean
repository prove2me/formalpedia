-- Prove2me | solution 1 for GlobalTheory.CompactDualExists.image_expU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:27:20.82354+00:00
-- url     : https://prove2.me/submissions/b977e9d4-3875-4cbf-a621-ed297e8db9c8

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPosFiniteDensityOfAlmostTranslationInvaria
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_CompactDualExists_mat_injective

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
theorem _root_.solution {P Q : ℕ} (S : Set (lieU P Q)) :
    expU '' S = {g : UpqT P Q | ∃ X ∈ S, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)} := by
  ext g
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, h⟩
    exact ⟨X, hX, mat_injective h.symm⟩
end GlobalTheory.CompactDualExists
