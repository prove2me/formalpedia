-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContLine.facyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:35.332536+00:00
-- url     : https://prove2.me/submissions/b1e86c89-bbb2-452c-9de3-e71ebfba174e

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_1f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparationStatement
import Definitions.hex_96.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalPropertyStatement
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_13.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrToContInjective
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_CompanionTheory_ContLine_acr_toCont_injective
import Theorems.hex_62.hex_1e.Thm_GlobalTheory_CompanionTheory_ContLine_facyc_of
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_CompanionTheory_ContLine_step_fixed
import Theorems.hex_dd.hex_23.Thm_GlobalTheory_CompanionTheory_ContLine_step_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContLine
variable {l : ℕ} [Fact l.Prime]
variable {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (ε : Eps l) (k : Bool) (n : ℕ) (ρ : ℕ → ℕ) (hρ : Slow ρ)
namespace GlobalTheory.CompanionTheory.ContLine
theorem _root_.solution (T : (F.pt κ).Elements) :
    ((flt F κ ε k n ρ hρ).comap (gE F κ k n)).FAcyc ((line ε (F.pt κ)).i.app T) ((line ε (F.pt κ)).γ.app T) :=
  facyc_of _ _ _ (acr_toCont_injective T.1 n) (fun r x hx hg => step_fixed F κ ε k n ρ hρ T r x hx hg)
    (fun r x hx => step_surj F κ ε k n ρ hρ T r x hx)
end GlobalTheory.CompanionTheory.ContLine
