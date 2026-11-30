-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.form_mem_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:30:13.96847+00:00
-- url     : https://prove2.me/submissions/8c4a4adc-1c09-439e-bdd1-8bfa7d0f2525

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Theorems.hex_4c.hex_16.Thm_PositivityTheory_HtPt_Rh_mem_pInt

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
theorem _root_.solution (p : ℕ) [NeZero p] {ι : Type} [Fintype ι] (l : ι → R) :
    (toC C R _ ∘ₗ formR R p ι) l ∈ linFun (C := C) R p (ι → ZMod p) := by
  rw [linFun, Submodule.mem_inf]
  have hf : (toC C R _ ∘ₗ formR R p ι) l = fun x => algebraMap R C (∑ i, l i * ((x i).val : R)) := rfl
  rw [hf]
  refine ⟨fun x => ⟨∑ i, l i * ((x i).val : R), rfl⟩, ?_⟩
  intro x y
  rw [mem_pInt]
  refine ⟨-∑ i, l i * ((((x i).val + (y i).val) / p : ℕ) : R), ?_⟩
  have key : ∀ i, (((x i + y i).val : ℕ) : R) = ((x i).val : R) + (y i).val - p * ((((x i).val + (y i).val) / p : ℕ) : R) := by
    intro i
    rw [ZMod.val_add, eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_add]
  simp only [Pi.add_apply, key]
  simp only [← map_sub, ← map_neg, ← map_natCast (algebraMap R C), ← map_mul]
  congr 1
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end PositivityTheory.HtPt.Rh
