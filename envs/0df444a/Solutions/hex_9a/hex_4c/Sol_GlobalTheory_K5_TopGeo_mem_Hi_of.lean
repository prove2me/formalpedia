-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.mem_Hi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:18.726305+00:00
-- url     : https://prove2.me/submissions/c5021348-4e67-4944-a32f-621d1cc863b0

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_84.hex_cc.Thm_GlobalTheory_K5_TopGeo_fix_zeta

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
theorem _root_.solution {T : Tower p Ω} {h : Gal p Ω} (hG : h ∈ Ggeo p Ω) (hq : ∀ n, h (T.qq n) = T.qq n) :
    h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n :=
  Subgroup.mem_inf.2 ⟨hG, Subgroup.mem_iInf.2 fun n => Subgroup.mem_inf.2
    ⟨MulAction.mem_stabilizer_iff.2 (fix_zeta T n hG), MulAction.mem_stabilizer_iff.2 (hq n)⟩⟩
end GlobalTheory.K5.TopGeo
