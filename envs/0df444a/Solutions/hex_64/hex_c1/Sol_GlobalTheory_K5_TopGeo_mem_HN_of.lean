-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.mem_HN_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:00.313834+00:00
-- url     : https://prove2.me/submissions/850cb25c-f326-4139-bd76-aca19c246889

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_e9.hex_96.Thm_GlobalTheory_K5_TopGeo_mem_Hi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TopGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TopGeo
theorem _root_.solution {T : Tower p Ω} {h : Gal p Ω} (hh : h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n) (N : ℕ) :
    h ∈ Ggeo p Ω ⊓ MulAction.stabilizer (Gal p Ω) (T.qq N) :=
  Subgroup.mem_inf.2 ⟨(mem_Hi hh).1, MulAction.mem_stabilizer_iff.2 ((mem_Hi hh).2 N)⟩
end GlobalTheory.K5.TopGeo
