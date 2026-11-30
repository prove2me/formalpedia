-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.UniSol.coeffSpan_unisolvent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:23:09.678129+00:00
-- url     : https://prove2.me/submissions/81a4aede-610a-46ed-8117-c4c78f47a783

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Theorems.hex_11.hex_0b.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_exists_finset_separating
import Theorems.hex_9a.hex_85.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_finiteDimensional_coeffSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.UniSol
namespace GlobalTheory.CompanionTheory.CTFin.UniSol
theorem _root_.solution : ∀ (K W : Type) [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ K W), ∃ S : Finset K, ∀ c ∈ GlobalTheory.Published.AutFin.coeffSpan ρ, (∀ κ ∈ S, c κ = 0) → c = 0 := by
  intro K W _ _ _ _ ρ
  haveI := finiteDimensional_coeffSpan ρ
  exact exists_finset_separating _
end GlobalTheory.CompanionTheory.CTFin.UniSol
