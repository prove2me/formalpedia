-- Prove2me | solution 1 for GlobalTheory.NormSum.Compare.ArchOne.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:56.817456+00:00
-- url     : https://prove2.me/submissions/50cde601-2794-42a6-86fe-ca4bc0e9fec2

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTotallyComplexExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory.NormSum GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Compare
namespace GlobalTheory.NormSum.Compare
namespace ArchOne
theorem _root_.solution {G G' : D7 → ℕ → Prop} (hG : ∀ D Q, G' D Q → G D Q) (h : ArchOne G) : ArchOne G' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun D cc δ t0 Q h1 h2 h3 => h D cc δ t0 Q h1 h2 (hG D Q h3)⟩
end ArchOne
end GlobalTheory.NormSum.Compare
