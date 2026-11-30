-- Prove2me | solution 1 for P2M_GlobalTheory_BK_BKDat_isHausdorff_Y__206296a4d6cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:53:34.646482+00:00
-- url     : https://prove2.me/submissions/de6debb6-1867-401a-823b-200420ef4bb3

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
import Theorems.hex_45.hex_34.Thm_GlobalTheory_BK_eq_zero_of_norm_le_pow_of_lt_one
import Theorems.hex_96.hex_fb.Thm_GlobalTheory_BK_norm_coeff_pow_l_smul_le
import Theorems.hex_10.hex_fd.Thm_P2M_GlobalTheory_BK_BKDat_mem_Y__iff_coeff_24baf098f89f
import Theorems.hex_46.hex_d0.Thm_P2M_GlobalTheory_BK_BKDat_smodEq_Y__iff_32e8c64fad52

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K]
variable [CompleteSpace K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
open GlobalTheory.BK.BKDat
variable (D : BKDat O K l e a ι η H)
namespace GlobalTheory.BK.BKDat
theorem _root_.solution : IsHausdorff (Ideal.span {(l : O)}) D.Y' := ⟨fun x hx => by
  have hE : ∀ n τ i k, ‖coeff k ((E K l e ^ η • (x : Vec K a ι)) τ i)‖ ≤ ‖(l : K)‖ ^ n := by
    intro n
    obtain ⟨z, hz, h⟩ := (D.smodEq_Y'_iff x 0 n).1 (hx n)
    rw [ZeroMemClass.coe_zero, sub_zero] at h
    rw [h, smul_comm]
    exact norm_coeff_pow_l_smul_le ((D.mem_Y'_iff_coeff).1 hz).1 n
  have h0 : E K l e ^ η • (x : Vec K a ι) = 0 := funext fun τ => funext fun i => ext fun k =>
    eq_zero_of_norm_le_pow_of_lt_one (norm_nonneg _) (norm_l_lt_one l) fun n => hE n τ i k
  exact Subtype.ext (((isUnit_E (K := K) l e).pow η).smul_left_cancel.1 (h0.trans (smul_zero _).symm))⟩
end GlobalTheory.BK.BKDat
