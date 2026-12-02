-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FRootCls.eM_rootSys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:18:50.501168+00:00
-- url     : https://prove2.me/submissions/a61e8ad9-6547-46b6-9e35-34688e42ffba

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_55.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimResZetaX
import Theorems.hex_e7.hex_f5.Thm_GlobalTheory_CompanionTheory_FRootCls_eM_root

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FRootCls
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.FRootCls
theorem _root_.solution (hL : LcSpec) (hM : MorCup) (hEt : EtRoot) (hRR : RedRoot) (E : EtIn) (hN : LcNat) (H : RIn l) (r : Roots l)
    (M : Model l K) (i : ℤ) (n : ℕ) : eM hN H r M n i 0 ((rootSys E.op E.red hRR r M i).1 n) = oneH (AcrEl M.P n) :=
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  eM_root hL hM hEt E.gen hN H r M n i
end GlobalTheory.CompanionTheory.FRootCls
