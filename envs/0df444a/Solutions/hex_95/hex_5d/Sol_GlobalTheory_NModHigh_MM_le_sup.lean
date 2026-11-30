-- Prove2me | solution 1 for GlobalTheory.NModHigh.MM_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:00:14.218453+00:00
-- url     : https://prove2.me/submissions/0f6ee547-6aba-4613-900a-4c75b11b496c

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_2f.hex_65.Thm_GlobalTheory_NModHigh_smul_mem_MMHigh
import Theorems.hex_29.hex_27.Thm_GlobalTheory_NModHigh_L_le_MM
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_BK_PhiMod_eq_sum_phi_bas
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a]
variable [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι) {v : Vec K a ι}
    (hv : v ∈ P.MM) : v ∈ P.L.restrictScalars O ⊔ MMHigh P := by
  have hc : ∀ τ i, (P.mxInv τ *ᵥ v τ) i ∈ S O K e := fun τ i =>
    P.mem_extc_iff.1 (mem_tot.1 hv τ) i
  choose g hg h hh hgh using fun p : ZMod a × ι => (hR.eq_add _).1 (hc p.1 p.2)
  rw [P.eq_sum_phi_bas v]
  have h1 : (∑ i, (fun τ => (P.mxInv τ *ᵥ v τ) i) • P.phi (bas i)) =
      (∑ i, (fun τ => g (τ, i)) • P.phi (bas i)) +
        ∑ i, (fun τ => (h (τ, i) : K⟦X⟧)) • P.phi (bas i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    funext τ
    exact hgh (τ, i)
  rw [h1]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Submodule.sum_mem _ fun i _ =>
      P.smul_tot_mem_ext (fun τ => hg (τ, i)) (P.phi_mem_L (P.bas_mem_M i))
  · exact Submodule.sum_mem _ fun i _ => smul_mem_MMHigh P
      (fun τ => ⟨(h (τ, i)).2, mem_SHigh.1 (hh (τ, i))⟩)
      (L_le_MM P (P.phi_mem_L (P.bas_mem_M i)))
end GlobalTheory.NModHigh
