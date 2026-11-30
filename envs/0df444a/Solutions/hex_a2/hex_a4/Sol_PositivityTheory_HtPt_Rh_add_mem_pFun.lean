-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.add_mem_pFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:33:36.638161+00:00
-- url     : https://prove2.me/submissions/3710cfdf-52bb-466f-91df-e7c9c2053db8

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin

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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
variable {C : Type} [Field C] (R : Type) [CommRing R] [Algebra R C]
variable {R}
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {h : (ι → ZMod p) → C} (hh : h ∈ addFun R p (ι → ZMod p))
    (h1 : ∀ i, h (Pi.single i 1) ∈ pInt (C := C) R p) : h ∈ pFun R p (ι → ZMod p) := by
  have h0 : h 0 ∈ pInt (C := C) R p := by
    have := neg_mem (hh 0 0)
    simpa using this
  let S : AddSubmonoid (ι → ZMod p) :=
    { carrier := {x | h x ∈ pInt (C := C) R p}
      add_mem' := by
        intro a b ha hb
        have e : h (a + b) = (h (a + b) - h a - h b) + h a + h b := by ring
        show h (a + b) ∈ pInt (C := C) R p
        rw [e]
        exact add_mem (add_mem (hh a b) ha) hb
      zero_mem' := h0 }
  have hall : ∀ x, x ∈ S := by
    intro x
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun i _ => ?_
    have e : Pi.single i (x i) = (x i).val • (Pi.single i (1 : ZMod p) : ι → ZMod p) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_apply, hj]
    rw [e]
    exact nsmul_mem (show (Pi.single i (1 : ZMod p) : ι → ZMod p) ∈ S from h1 i) _
  rw [pFun, Submodule.mem_pi]
  intro x _
  exact hall x
end PositivityTheory.HtPt.Rh
