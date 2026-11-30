-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.cong_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:55.419526+00:00
-- url     : https://prove2.me/submissions/c4662dc0-7c7e-4d69-a6f8-bf89b96f0e5f

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_c6.hex_50.Thm_GlobalTheory_K5_TopGeo_isInt_map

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
theorem _root_.solution (g : Gal p Ω) {k : ℕ} {x y : Ω} (h : Cong p k x y) : Cong p k (g x) (g y) := by
  obtain ⟨z, hz, e⟩ := h
  refine ⟨g z, isInt_map g hz, ?_⟩
  rw [← map_sub, e, map_mul, map_pow, map_natCast]
end GlobalTheory.K5.TopGeo
