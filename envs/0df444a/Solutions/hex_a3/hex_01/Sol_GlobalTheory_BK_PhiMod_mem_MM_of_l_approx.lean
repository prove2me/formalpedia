-- Prove2me | solution 1 for GlobalTheory.BK.PhiMod.mem_MM_of_l_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:18.52813+00:00
-- url     : https://prove2.me/submissions/7ada63c1-3560-44ca-9e46-ad3e6818e01f

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_a5.hex_98.Thm_GlobalTheory_BK_dvd_mulVec
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_BK_mem_S_of_approx
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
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
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)
namespace GlobalTheory.BK.PhiMod
theorem _root_.solution {w : Vec K a ι} (h : ∀ k : ℕ, ∃ s ∈ P.MM, ∀ m, ∃ g ∈ P.MM,
    w - (s + (l : K) ^ k • g) ∈ uPow K a ι m) : w ∈ P.MM := by
  refine mem_tot.2 fun τ => P.mem_extc_iff.2 fun i => mem_S_of_approx (l := l) fun k => ?_
  obtain ⟨s, hs, H⟩ := h k
  refine ⟨_, P.mem_extc_iff.1 (mem_tot.1 hs τ) i, fun m => ?_⟩
  obtain ⟨g, hg, H'⟩ := H m
  refine ⟨_, P.mem_extc_iff.1 (mem_tot.1 hg τ) i, ?_⟩
  have := dvd_mulVec (P.mxInv τ) (H' τ) i
  simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_smul] using this
end GlobalTheory.BK.PhiMod
