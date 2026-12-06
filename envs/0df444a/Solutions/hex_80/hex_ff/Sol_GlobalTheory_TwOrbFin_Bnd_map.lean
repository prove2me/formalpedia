-- Prove2me | solution 1 for GlobalTheory.TwOrbFin.Bnd.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:45:58.826504+00:00
-- url     : https://prove2.me/submissions/f8206f3e-1ac4-4c1c-b898-530341ec0169

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentativesStatement
import Definitions.hex_31.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecompositionStatement
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecompositionStatement
import Definitions.hex_a2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedDoubleCosetsLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TwOrbFin
variable {H : Type} [Group H]
variable {K₀ : Subgroup H}
namespace GlobalTheory.TwOrbFin
namespace Bnd
theorem _root_.solution (θ : H →* H) (hθ : ∀ k ∈ K₀, θ k ∈ K₀) {D : Set H} (hD : Bnd K₀ D) : Bnd K₀ (θ '' D) := by
  obtain ⟨S, hS⟩ := hD
  refine ⟨S.image θ, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨s, hs, k, hk, rfl⟩ := hS d hd
  exact ⟨θ s, Finset.mem_image.2 ⟨s, hs, rfl⟩, θ k, hθ k hk, map_mul θ s k⟩
end Bnd
end GlobalTheory.TwOrbFin
