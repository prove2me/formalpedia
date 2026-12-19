-- Prove2me | solution 1 for GlobalTheory.T.smooth_model_tensor_witt_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T11:05:10.277995+00:00
-- url     : https://prove2.me/submissions/027f1848-cb74-4565-a3a2-17aa9abfb350

import Mathlib
import Definitions.hex_4b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelTensorWittComparison
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelTensorWittComparisonStatement
import Theorems.hex_44.hex_a8.Thm_GlobalTheory_CompanionTheory_BcAcris_bc_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K), M.Sm → ∀ j n, Tens (WittVector l r.k) (N := fun _ : Unit => AW r) (M := fun _ => (Wc.HS l (B.schFn M.p) r.ρ j).M n) (M' := Mid.HM r M n j) fun _ a y => idA r a • bWL r M n j y := by
  first | exact @GlobalTheory.CompanionTheory.BcAcris.bc_tens | exact GlobalTheory.CompanionTheory.BcAcris.bc_tens | (intros; apply GlobalTheory.CompanionTheory.BcAcris.bc_tens <;> assumption)
end _root_.GlobalTheory.T
