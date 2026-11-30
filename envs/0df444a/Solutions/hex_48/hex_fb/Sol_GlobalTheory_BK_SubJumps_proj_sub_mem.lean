-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.proj_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:21:28.623379+00:00
-- url     : https://prove2.me/submissions/ce470d44-b665-4970-a7ee-9959a4627109

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_1d.hex_4c.Thm_GlobalTheory_BK_SubJumps_smul_mem_of_invL
import Theorems.hex_9a.hex_5c.Thm_GlobalTheory_BK_SubJumps_shiftE_le
import Theorems.hex_48.hex_c0.Thm_GlobalTheory_BK_SubJumps_shiftE_zero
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
    (hx : x ∈ D.ext (Rpi O K l e)) :
    proj D.toPhiMod n x - cst (K := K) l e n • x ∈ shiftE l e 1 (D.ext (Rpi O K l e)) := by
  induction n with
  | zero => rw [proj_zero]; simp [cst]
  | succ n ih =>
    have hp : proj D.toPhiMod n x ∈ D.ext (Rpi O K l e) := by
      have h1 := shiftE_le (invL_A_le_Rpi l e) (D.ext (Rpi O K l e)) (show (0 : ℤ) ≤ 1 by omega) ih
      rw [shiftE_zero] at h1
      simpa using add_mem h1 (smul_mem_of_invL (invL_A_le_Rpi l e) _ (cst (K := K) l e n) hx)
    have h2 := GlobalTheory.Proof.eulerE_add_smul_mem_eisenstein_shift_graded.EN_add_smul_mem_shiftE' D 0 _ ((shiftE_zero _).2 hp)
    simp only [zero_mul, Int.cast_zero, zero_smul, add_zero, zero_add] at h2
    have h3 := smul_mem_of_invL (invL_A_le_Rpi l e) _ ((((n + 1 : ℕ) : ℤ) * e * l : ℤ) : K) ih
    have : proj D.toPhiMod (n + 1) x - cst (K := K) l e (n + 1) • x = D.EN (proj D.toPhiMod n x) +
        ((((n + 1 : ℕ) : ℤ) * e * l : ℤ) : K) • (proj D.toPhiMod n x - cst (K := K) l e n • x) := by
      rw [proj_succ, cst, smul_sub, smul_smul]
      abel
    rw [this]
    exact add_mem h2 h3
end GlobalTheory.BK.SubJumps
