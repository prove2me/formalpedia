-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.locFree_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:44.960224+00:00
-- url     : https://prove2.me/submissions/bce58ec0-f340-48af-9ead-1adb6c0c8dc9

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_a8.hex_87.Thm_PositivityTheory_Xgn_A_summand_of_quot_exists_dual
import Theorems.hex_c8.hex_46.Thm_PositivityTheory_Xgn_A_summand_of_quot_locFree_of_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
    {N r : ℕ} {L : AddSubgroup V} {A : AddSubgroup W} (hL : LocFree R N L)
    (hA : ∀ a ∈ R, ∀ e ∈ A, a • e ∈ A) (hr : Module.finrank Ω W = r)
    (j : W →ₗ[Ω] V) (π : V →ₗ[Ω] W) (h1 : ∀ w, π (j w) = w) (h2 : ∀ w ∈ A, j w ∈ L)
    (h3 : ∀ v ∈ L, π v ∈ A) : LocFree R r A := by
  obtain ⟨-, k, φ, v, hvL, hφ, hv⟩ := exists_dual R hL
  refine locFree_of_dual R hA hr (fun i => φ i ∘ₗ j) (fun i => π (v i)) (fun i => h3 _ (hvL i))
    (fun i e he => hφ i _ (h2 e he)) fun e => ?_
  have := congrArg π (hv (j e))
  rw [h1] at this
  simpa using this
end PositivityTheory.Xgn.GoodLatticeBaseChange
