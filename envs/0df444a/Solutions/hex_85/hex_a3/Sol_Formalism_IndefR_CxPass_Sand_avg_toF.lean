-- Prove2me | solution 1 for Formalism.IndefR.CxPass.Sand.avg_toF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:40:00.114631+00:00
-- url     : https://prove2.me/submissions/3c73659a-e0cf-454f-8759-a9d6cda1c574

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Theorems.hex_73.hex_60.Thm_Formalism_IndefR_CxPass_Sand_IsPr_unique
import Theorems.hex_04.hex_49.Thm_Formalism_IndefR_CxPass_Sand_IsPr_smul
import Theorems.hex_c7.hex_3e.Thm_Formalism_IndefR_CxPass_Sand_aniso
import Theorems.hex_5d.hex_ab.Thm_Formalism_IndefR_CxPass_Sand_toF_eq
import Theorems.hex_01.hex_39.Thm_Formalism_IndefR_CxPass_Sand_isPr_Phi
import Theorems.hex_46.hex_d3.Thm_Formalism_IndefR_CxPass_Sand_range_vE_full
import Theorems.hex_1b.hex_77.Thm_Formalism_IndefR_CxPass_Sand_range_vE_lvl
import Theorems.hex_2d.hex_ed.Thm_Formalism_IndefR_CxPass_Sand_equivFun_symm_act
import Theorems.hex_b0.hex_75.Thm_Formalism_IndefR_CxPass_Sand_action_preserves_idempotent_range
import Theorems.hex_9c.hex_90.Thm_Formalism_IndefR_CxPass_Sand_gaMat_mem
import Theorems.hex_46.hex_6f.Thm_Formalism_IndefR_CxPass_Sand_isPr_e
import Theorems.hex_6b.hex_cc.Thm_Formalism_IndefR_CxPass_Sand_isPr_down
import Theorems.hex_71.hex_66.Thm_Formalism_IndefR_CxPass_Sand_M_eq
import Theorems.hex_a2.hex_eb.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_aniso
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_4c.hex_3d.Thm_Formalism_L2_DIV_action_preserves_lattice
import Theorems.hex_35.hex_2f.Thm_Formalism_L2_DIV_exists_int_of_pow_eq_one
import Theorems.hex_7c.hex_fd.Thm_Formalism_L2_DIV_level_part_spec
import Theorems.hex_20.hex_96.Thm_Formalism_L2_DIV_psi_pow
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.Sand
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (hOk : B.Ok s)
  {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Z : Submodule K B.S.Forms)
  (hZ : ∀ g : G, Z ≤ Z.comap (B.r g)) (P : Subgroup G) (ψ : P →* Kˣ)
include hv0 hOk hX hZ
namespace Formalism.IndefR.CxPass.Sand
theorem _root_.solution [Fintype P] : ∀ f ∈ B.Mt (Lvl.full X), ∃ f' ∈ B.Mt ⟨X, P, ψ⟩,
    ∑ k : P, (((ψ k)⁻¹ : Kˣ) : K) • B.r (k : G) (B.toF (Lvl.full X) Z ((B.Pq (Lvl.full X) Z).mulVec f)) =
      B.toF ⟨X, P, ψ⟩ Z ((B.Pq ⟨X, P, ψ⟩ Z).mulVec f') := by
  intro f hf
  have hH := aniso hv0 (hOk.hpos v0)
  have hfN : B.vE (Lvl.full X) *ᵥ f ∈ B.S.nabLat := hf
  have hM := M_eq B P ψ
  have hu0 : B.vE (Lvl.full X) *ᵥ f ∈ LinearMap.range (B.S.gaMat B.r (idemOf X)).mulVecLin := by
    rw [← range_vE_full]
    exact ⟨f, rfl⟩
  have hMuN : (∑ k : P, (((ψ k)⁻¹ : Kˣ) : K) • B.S.actMat B.r (k : G)) *ᵥ (B.vE (Lvl.full X) *ᵥ f) ∈
      B.S.nabLat := by
    rw [Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Matrix.smul_mulVec]
    have hpow : ((((ψ k)⁻¹ : Kˣ) : K)) ^ Nat.card P = 1 := by
      rw [← map_inv]
      exact psi_pow P ψ k⁻¹
    obtain ⟨b, hb⟩ := exists_int_of_pow_eq_one Nat.card_pos.ne' hpow
    rw [← hb]
    exact Submodule.smul_mem _ b ((action_preserves_lattice K B.S G B.r hOk.act k).1 _ hfN)
  have hMul : (∑ k : P, (((ψ k)⁻¹ : Kˣ) : K) • B.S.actMat B.r (k : G)) *ᵥ (B.vE (Lvl.full X) *ᵥ f) ∈
      B.S.lvlPart B.r P ψ := by
    rw [hM, Matrix.smul_mulVec, ← level_part_spec K B.S G B.r P ψ]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  have hMuE : (∑ k : P, (((ψ k)⁻¹ : Kˣ) : K) • B.S.actMat B.r (k : G)) *ᵥ (B.vE (Lvl.full X) *ᵥ f) ∈
      LinearMap.range (B.S.gaMat B.r (idemOf X)).mulVecLin := by
    rw [hM, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (gaMat_mem B (fun g x hx => action_preserves_idempotent_range B hX g hx) _ hu0)
  have hMu : (∑ k : P, (((ψ k)⁻¹ : Kˣ) : K) • B.S.actMat B.r (k : G)) *ᵥ (B.vE (Lvl.full X) *ᵥ f) ∈
      LinearMap.range (B.vE ⟨X, P, ψ⟩).mulVecLin := by
    rw [range_vE_lvl B hX P ψ]
    exact ⟨hMuE, hMul⟩
  obtain ⟨fb, hfb⟩ := hMu
  rw [Matrix.mulVecLin_apply] at hfb
  refine ⟨fb, ?_, ?_⟩
  · show B.vE ⟨X, P, ψ⟩ *ᵥ fb ∈ B.S.nabLat
    rw [hfb]
    exact hMuN
  · have h0 := isPr_Phi B hv0 hOk (Lvl.full X) hX Z f
    have h1 := (isPr_e B hv0 hOk hX Z hZ P ψ h0).smul (Nat.card P : K)
    rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← hM] at h1
    have h2 := isPr_down B hv0 hOk hX Z hZ P ψ h1 hMul
    have h3 := isPr_Phi B hv0 hOk ⟨X, P, ψ⟩ hX Z fb
    rw [hfb] at h3
    have h4 := h2.unique hH h3
    rw [toF_eq B ⟨X, P, ψ⟩ Z fb, ← h4, Matrix.sum_mulVec, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toF_eq, equivFun_symm_act, Matrix.smul_mulVec, map_smul]
end Formalism.IndefR.CxPass.Sand
