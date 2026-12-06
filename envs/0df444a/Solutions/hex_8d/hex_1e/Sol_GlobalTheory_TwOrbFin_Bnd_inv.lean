-- Prove2me | solution 1 for GlobalTheory.TwOrbFin.Bnd.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:45:20.032896+00:00
-- url     : https://prove2.me/submissions/13abba4a-c537-4249-b8d2-b7ef9fa75270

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
theorem _root_.solution (hc : Cmd K₀) {D : Set H} (hD : Bnd K₀ D) : Bnd K₀ {g | g⁻¹ ∈ D} := by
  choose Sc hSc using hc
  obtain ⟨S, hS⟩ := hD
  refine ⟨S.biUnion fun s => Sc s⁻¹, ?_⟩
  intro g hg
  obtain ⟨s, hs, k, hk, e⟩ := hS _ hg
  obtain ⟨s', hs', k', hk', e'⟩ := hSc s⁻¹ k⁻¹ (K₀.inv_mem hk)
  refine ⟨s', Finset.mem_biUnion.2 ⟨s, hs, hs'⟩, k', hk', ?_⟩
  rw [← e', ← _root_.mul_inv_rev, ← e, inv_inv]
end Bnd
end GlobalTheory.TwOrbFin
