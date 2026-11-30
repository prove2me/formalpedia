-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.mem_shiftE_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:48:01.535727+00:00
-- url     : https://prove2.me/submissions/4537ae91-a1db-4034-8d05-92ff7db561fd

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_12.hex_d8.Thm_GlobalTheory_BK_BKDat_smul_mem_Mext
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_fe.hex_d0.Thm_GlobalTheory_BK_FilAn_mem_extInvL_of_Ezpow_smul
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE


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
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (D : BKDat O K l e a ι η H) {v : Vec K a ι}
    (hv : v ∈ D.ext (invL l (A O K))) (h : v ∈ shiftE l e 1 (D.ext (Rpi O K l e))) :
    v ∈ shiftE l e 1 (D.ext (invL l (A O K))) := by
  rw [mem_shiftE] at h ⊢
  refine FilAn.mem_extInvL_of_Ezpow_smul D.toPhiMod (i := (η : ℤ) + 1) h ?_
  rw [smul_smul, ← Ezpow_add, show (η : ℤ) + 1 + -1 = ((η : ℕ) : ℤ) by ring, Ezpow_natCast]
  exact D.smul_mem_Mext (le_away _ _) hv
end GlobalTheory.BK.SubJumps
