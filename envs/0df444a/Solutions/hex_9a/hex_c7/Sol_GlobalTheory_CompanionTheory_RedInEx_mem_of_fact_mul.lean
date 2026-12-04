-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedInEx.mem_of_fact_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:42:44.760258+00:00
-- url     : https://prove2.me/submissions/c990e80e-ec8e-4a4b-ae0a-7ccfadbe06f4

import Mathlib
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_af.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_JEqPdPow
import Definitions.hex_76.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowersOnFiltration
import Theorems.hex_17.hex_56.Thm_GlobalTheory_CompanionTheory_RedInEx_mem_of_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedInEx
variable {A : Type} [CommRing A] {I : Ideal A} {γ : DividedPowers I} {l s : ℕ}
namespace GlobalTheory.CompanionTheory.RedInEx
theorem _root_.solution (hb : TFBase γ l s) (k : ℕ) (x : A) (h : (k.factorial : A) * x ∈ I) : x ∈ I := by
  obtain ⟨N, u, hu⟩ := hb.dv _ k.factorial_ne_zero
  refine mem_of_pow_mul hb N x ?_
  rw [← hu, mul_comm _ u, mul_assoc]
  exact Ideal.mul_mem_left _ _ h
end GlobalTheory.CompanionTheory.RedInEx
