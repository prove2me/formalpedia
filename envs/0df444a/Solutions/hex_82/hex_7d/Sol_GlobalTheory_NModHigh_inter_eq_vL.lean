-- Prove2me | solution 1 for GlobalTheory.NModHigh.inter_eq_vL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:36.619804+00:00
-- url     : https://prove2.me/submissions/a413df37-6902-4125-add5-76418d97b585

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_72.hex_3d.Thm_GlobalTheory_NModHigh_MMHigh_le_MM
import Theorems.hex_c5.hex_3e.Thm_GlobalTheory_NModHigh_coord_dvd_of_mem_MMHigh
import Theorems.hex_29.hex_27.Thm_GlobalTheory_NModHigh_L_le_MM
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_BK_PhiMod_eq_sum_phi_bas
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_eb.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ImageStableDegreeBounds_mem_mulL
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
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a]
variable [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι) :
    P.L.restrictScalars O ⊓ MMHigh P = vL P l := by
  ext v
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨hL, hH⟩
    have hc : ∀ τ i, ∃ g ∈ A O K, (P.mxInv τ *ᵥ v τ) i = ((X : K⟦X⟧) ^ e) ^ l * g := fun τ i =>
      (hR.inter_eq _).1 ⟨P.mem_extc_iff.1 (mem_tot.1 hL τ) i,
        ⟨⟨_, P.mem_extc_iff.1 (mem_tot.1 (MMHigh_le_MM P hH) τ) i⟩,
          mem_SHigh.2 (coord_dvd_of_mem_MMHigh P hH τ i), rfl⟩⟩
    choose g hg hgv using fun p : ZMod a × ι => hc p.1 p.2
    refine mem_mulL.2 ⟨∑ i, (fun τ => g (τ, i)) • P.phi (bas i), Submodule.sum_mem _ fun i _ =>
      P.smul_tot_mem_ext (fun τ => hg (τ, i)) (P.phi_mem_L (P.bas_mem_M i)), ?_⟩
    conv_rhs => rw [P.eq_sum_phi_bas v]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext τ j
    simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
    rw [hgv (τ, i), mul_assoc]
  · rintro h
    obtain ⟨y, hy, rfl⟩ := mem_mulL.1 h
    have h1 := P.L.smul_mem (⟨_, pow_mem (pow_mem HasU.X_mem e) l⟩ : A O K) hy
    have h2 := Submodule.smul_mem_smul (r := (⟨_, pow_mem (pow_mem HasU.X_mem e) l⟩ : S O K e))
      (mem_SHigh.2 (show (X : K⟦X⟧) ^ (l * e) ∣ (X ^ e) ^ l by rw [← pow_mul, mul_comm])) (L_le_MM P hy)
    rw [Subalgebra.smul_def] at h1 h2
    exact ⟨h1, h2⟩
end GlobalTheory.NModHigh
