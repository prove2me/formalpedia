-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.proj_mem_shiftE_Man
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:49:31.023059+00:00
-- url     : https://prove2.me/submissions/3325903a-ae44-4137-8c47-ba8fa18971d2

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_1d.hex_4c.Thm_GlobalTheory_BK_SubJumps_smul_mem_of_invL
import Theorems.hex_f3.hex_3a.Thm_GlobalTheory_BK_SubJumps_EN_mem_shiftE_Man
import Theorems.hex_69.hex_cf.Thm_GlobalTheory_BK_SubJumps_proj_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
variable (P : PhiMod O K l e a ι)
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (D : BKDat O K l e a ι η H) (n : ℕ) (k : ℤ) {y : Vec K a ι}
    (hy : y ∈ shiftE l e k (D.Mext (Rpi O K l e))) :
    proj D.toPhiMod n y ∈ shiftE l e k (D.Mext (Rpi O K l e)) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [proj_succ]
    exact add_mem (EN_mem_shiftE_Man D k ih) (smul_mem_of_invL (invL_A_le_Rpi l e) _ _ ih)
end GlobalTheory.BK.SubJumps
