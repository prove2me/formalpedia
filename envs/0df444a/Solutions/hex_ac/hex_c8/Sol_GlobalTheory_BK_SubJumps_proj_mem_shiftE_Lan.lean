-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.proj_mem_shiftE_Lan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:00:19.737161+00:00
-- url     : https://prove2.me/submissions/09b32127-b91e-414c-8828-96bc9a363823

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_92.hex_30.Thm_GlobalTheory_BK_SubJumps_proj_zero
import Theorems.hex_69.hex_cf.Thm_GlobalTheory_BK_SubJumps_proj_succ
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_43.hex_ac.Thm_P2M_GlobalTheory_Proof_eulerE_add_smul_mem_eisenstein_shift_graded_EN_add_smul_mem_shiftE__1f5950d640ec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
variable (P : PhiMod O K l e a ι)
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (D : BKDat O K l e a ι η H) (n : ℕ) {x : Vec K a ι}
    (hx : x ∈ shiftE l e 1 (D.ext (Rpi O K l e))) :
    proj D.toPhiMod n x ∈ shiftE l e ((n : ℤ) + 1) (D.ext (Rpi O K l e)) := by
  induction n with
  | zero => rw [proj_zero]; simpa using hx
  | succ n ih =>
    rw [proj_succ]
    have := GlobalTheory.Proof.eulerE_add_smul_mem_eisenstein_shift_graded.EN_add_smul_mem_shiftE' D ((n : ℤ) + 1) _ ih
    push_cast at this ⊢
    exact this
end GlobalTheory.BK.SubJumps
