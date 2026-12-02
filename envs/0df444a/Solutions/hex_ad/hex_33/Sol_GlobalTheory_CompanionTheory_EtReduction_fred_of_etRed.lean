-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtReduction.fred_of_etRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:12:26.174703+00:00
-- url     : https://prove2.me/submissions/ecd40e28-8a7c-4628-ad97-3a67d5f82a79

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
import Theorems.hex_82.hex_e9.Thm_GlobalTheory_CompanionTheory_EtReduction_lcRes_id
import Theorems.hex_9b.hex_98.Thm_GlobalTheory_CompanionTheory_EtReduction_zeta_red
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_CompanionTheory_EtReduction_red_lc_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtReduction
namespace GlobalTheory.CompanionTheory.EtReduction
theorem _root_.solution : EtRed → FRed := by
  intro hE E hN l _ H r K M n j x
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have : NeZero (l ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have key := hE E.gen E.red E.op (l ^ (n + 1)) (l ^ n) (pow_dvd_pow l n.le_succ) (El M.P) (El M.P)
    (probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) (n + 1)) (probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n) (gb M)
    (pts H r M (𝟭 _) (n + 1)) (pts H r M (𝟭 _) n) (redMor H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n)
    (fun c => 𝟙 _) (fun φ => (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun c f => (lcRes_id _ _).symm)
    (fun c => (Category.id_comp _).symm)
    (fun c => zeta_red r _ n) 0 j x
  exact (red_lc_sq hN H r M.P n j _).trans (congrArg _ key)
end GlobalTheory.CompanionTheory.EtReduction
