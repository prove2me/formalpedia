-- Prove2me | solution 1 for GlobalTheory.NormDl.tr_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:13.601382+00:00
-- url     : https://prove2.me/submissions/735140e7-5414-488e-a5d0-4c9080581576

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_2a.hex_70.Thm_GlobalTheory_NormDl_tr_subHom
import Theorems.hex_d8.hex_26.Thm_GlobalTheory_NormDl_subHom_period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution (l : ℕ) [NeZero l] {c : HahnSeries ℚ Ω} (h0 : c ≠ 0) (h : subHom ε 1 1 c = c) (j : ℕ) :
    subHom ε j 1 (∏ i ∈ Finset.range l, subHom ε (i : ℕ) l c) = ∏ i ∈ Finset.range l, subHom ε (i : ℕ) l c := by
  rw [map_prod]
  simp only [tr_subHom]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have h1 := Finset.prod_range_succ (fun i : ℕ => subHom ε ((i : ℚ) + j) l c) l
    rw [Finset.prod_range_succ'] at h1
    rw [add_comm (l : ℚ), subHom_period ε _ l h, Nat.cast_zero, zero_add] at h1
    rw [← mul_right_cancel₀ ((map_ne_zero _).2 h0) h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2; push_cast; ring
end GlobalTheory.NormDl
