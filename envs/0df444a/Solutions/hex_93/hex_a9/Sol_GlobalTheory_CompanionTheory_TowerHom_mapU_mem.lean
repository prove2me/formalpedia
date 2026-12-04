-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerHom.mapU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:13.127991+00:00
-- url     : https://prove2.me/submissions/09a0075d-fc78-4925-bc7b-63b2f24f0540

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_84.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueHom
import Definitions.hex_2f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallinePointUniversalLift
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerHom
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerHom
theorem _root_.solution {A A' : PAlg l} (φ : A ⟶ A') {x : A.U} (hx : x ∈ Ideal.span {(l : A.U)}) :
    mapU φ x ∈ Ideal.span {(l : A'.U)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
end GlobalTheory.CompanionTheory.TowerHom
