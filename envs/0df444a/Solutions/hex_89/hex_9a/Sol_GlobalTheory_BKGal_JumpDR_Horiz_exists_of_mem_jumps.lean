-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.exists_of_mem_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:36.531178+00:00
-- url     : https://prove2.me/submissions/d0496a4c-7a9b-4143-8ddf-595448952b1d

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Theorems.hex_e7.hex_46.Thm_GlobalTheory_BKGal_JumpDR_Horiz_shiftE_succ_le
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
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution (P : PhiMod O K l e a ι) {i : ℤ} (hi : i ∈ P.jumps) :
    ∃ y, y ∈ P.ext (invL l (A O K)) ∧ Ezpow K l e (-i) • y ∈ P.Mext (invL l (A O K)) ∧
      y ∉ P.filL (i + 1) := by
  have hne : P.filL (i + 1) ≠ P.filL i := hi
  have hle : P.filL (i + 1) ≤ P.filL i := by
    unfold PhiMod.filL
    exact sup_le_sup_right (inf_le_inf_left _ (shiftE_succ_le P i)) _
  obtain ⟨x, hx, hnx⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have hx' : x ∈ (P.ext (invL l (A O K)) ⊓ shiftE l e i (P.Mext (invL l (A O K)))) ⊔
      shiftE l e 1 (P.ext (invL l (A O K))) := hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx'
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.1 hu
  refine ⟨u, hu1, mem_shiftE.1 hu2, fun hu' => hnx ?_⟩
  have hv' : v ∈ P.filL (i + 1) := Submodule.mem_sup_right hv
  exact Submodule.add_mem _ hu' hv'
end GlobalTheory.BKGal.JumpDR.Horiz
