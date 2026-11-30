-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.sum_units_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:07:22.378622+00:00
-- url     : https://prove2.me/submissions/0867be1e-6b53-49bd-9157-d24f090d1609

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (ψ : MulChar F R) : ∑ a : Fˣ, ψ (a : F) = ∑ a : F, ψ a := by
  have h := Finset.sum_map (Finset.univ : Finset Fˣ) ⟨((↑) : Fˣ → F), Units.val_injective⟩ (fun a => ψ a)
  simp only [Function.Embedding.coeFn_mk] at h
  rw [← h]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  refine MulChar.map_nonunit ψ fun hu => ha ?_
  exact Finset.mem_map.2 ⟨hu.unit, Finset.mem_univ _, rfl⟩
end PositivityTheory.HtPt.Rb
