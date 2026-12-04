-- Prove2me | solution 1 for GlobalTheory.CommonQuot.common_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:41.731176+00:00
-- url     : https://prove2.me/submissions/7b45038a-4009-4d40-a548-9b85e2b97f5d

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_49.hex_9a.Thm_GlobalTheory_CommonQuot_map_hw
import Theorems.hex_61.hex_aa.Thm_GlobalTheory_CommonQuot_hw_of_inj
import Theorems.hex_96.hex_9e.Thm_GlobalTheory_CommonQuot_hw_lift
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_CommonQuot_genSub_stab
import Theorems.hex_57.hex_3e.Thm_GlobalTheory_CommonQuot_subset_gen
import Theorems.hex_63.hex_cd.Thm_GlobalTheory_CommonQuot_gen_le
import Theorems.hex_33.hex_c2.Thm_GlobalTheory_CommonQuot_max_spec
import Theorems.hex_a3.hex_01.Thm_GlobalTheory_CommonQuot_le_max_or_top
import Theorems.hex_01.hex_42.Thm_GlobalTheory_CommonQuot_qmap_surj
import Theorems.hex_bd.hex_66.Thm_GlobalTheory_CommonQuot_qmap_eq_zero
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_CommonQuot_qmap_act
import Theorems.hex_8f.hex_9a.Thm_GlobalTheory_CommonQuot_quot_of_ker
import Theorems.hex_09.hex_04.Thm_GlobalTheory_CommonQuot_incl_inj
import Theorems.hex_56.hex_d1.Thm_GlobalTheory_CommonQuot_incl_act
import Theorems.hex_4e.hex_2d.Thm_GlobalTheory_CommonQuot_incl_range
import Theorems.hex_37.hex_e8.Thm_GlobalTheory_CommonQuot_eq_zero_of_fst_snd
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_CommonQuot_pairP_mem_highestWeight
import Theorems.hex_c6.hex_76.Thm_GlobalTheory_CommonQuot_surj_of_gen
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
namespace GlobalTheory.CommonQuot
theorem _root_.solution : GlobalTheory.RealLift.MultOne → ∀ (R S : ℕ) (M M' : Formalism.BasicNotions.TH.GKMod R S)
    (Λ : Formalism.BasicNotions.TH.Ix R S → ℚ), GlobalTheory.RealLift.GenBy M Λ → GlobalTheory.RealLift.GenBy M' Λ →
    GlobalTheory.RealLift.Steep M Λ → GlobalTheory.RealLift.Steep M' Λ →
    ∃ (N : Formalism.BasicNotions.TH.GKMod R S) (π : M.V →ₗ[ℂ] N.V) (π' : M'.V →ₗ[ℂ] N.V),
      GlobalTheory.RealLift.IsQuot M N π ∧ GlobalTheory.RealLift.IsQuot M' N π' ∧ Formalism.MainNotions.SchurIrreducible.IrrGK N ∧
        GlobalTheory.RealLift.ScalarEnd N := by
  intro hMO R S M M' Λ ⟨v, hv, hvg⟩ ⟨v', hv', hvg'⟩ hM hM'
  let P := prodMod M M'
  let D : Submodule ℂ P.V := genSub P.act {pairP M M' v v'}
  have hDs : ∀ Z, ∀ y ∈ D, P.act Z y ∈ D := genSub_stab P.act _
  let X := subMod P D hDs
  let i := incl P D hDs
  obtain ⟨d0, hd0i⟩ := incl_range P D hDs (subset_gen P.act (pairP M M' v v'))
  let p1 : X.V →ₗ[ℂ] M.V := fstP M M' ∘ₗ i
  let p2 : X.V →ₗ[ℂ] M'.V := sndP M M' ∘ₗ i
  have hp1 : ∀ Z x, p1 (X.act Z x) = M.act Z (p1 x) := fun _ _ => rfl
  have hp2 : ∀ Z x, p2 (X.act Z x) = M'.act Z (p2 x) := fun _ _ => rfl
  have hp1d : p1 d0 = v := by
    show fstP M M' (i d0) = v; rw [hd0i]; rfl
  have hp2d : p2 d0 = v' := by
    show sndP M M' (i d0) = v'; rw [hd0i]; rfl
  have hL : IsKLieAct X.act := fun Y Z _ _ => X.lie Y Z

  have hd0 : IsHW X.act Λ d0 := by
    refine ⟨fun h => hv.1 ?_, hw_of_inj i (incl_act P D hDs) (incl_inj P D hDs) ?_⟩
    · rw [← hp1d, h, map_zero]
    · rw [hd0i]; exact pairP_mem_highestWeight M M' hv.2 hv'.2
  have hgen : genSub X.act {d0} = ⊤ := by
    rw [eq_top_iff]
    intro d _
    have hle : D ≤ (genSub X.act {d0}).map i := by
      refine gen_le _ ⟨d0, subset_gen _ _, hd0i⟩ ?_
      intro Z y hy
      obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.1 hy
      exact Submodule.mem_map.2 ⟨X.act Z s, genSub_stab _ _ Z s hs, incl_act P D hDs Z s⟩
    obtain ⟨s, hs, hsd⟩ := Submodule.mem_map.1 (hle d.2)
    have : s = d := incl_inj P D hDs hsd
    rwa [this] at hs
  have hst : GlobalTheory.RealLift.Steep X Λ := by
    intro a b hab w hw
    by_cases h1 : p1 w = 0
    · have h2 : p2 w ≠ 0 := by
        intro h2; apply hw.1
        exact incl_inj P D hDs (by rw [map_zero]; exact eq_zero_of_fst_snd M M' h1 h2)
      exact hM' a b hab _ ⟨h2, map_hw p2 hp2 hw.2⟩
    · exact hM a b hab _ ⟨h1, map_hw p1 hp1 hw.2⟩
  have hone := hMO R S X Λ d0 hd0 hgen hst
  obtain ⟨hmaxs, hmax0⟩ := max_spec hd0 hone
  let N := quotMod X (maxSub X d0) hmaxs
  let mk := qmap X (maxSub X d0) hmaxs
  have hmk : ∀ Z x, mk (X.act Z x) = N.act Z (mk x) := qmap_act X (maxSub X d0) hmaxs

  have hker : ∀ {Y : GKMod R S} (f : X.V →ₗ[ℂ] Y.V), (∀ Z x, f (X.act Z x) = Y.act Z (f x)) →
      f d0 ≠ 0 → LinearMap.ker f ≤ maxSub X d0 := by
    intro Y f hf hf0
    rcases le_max_or_top hgen (U := LinearMap.ker f) (fun Z y hy => by
        rw [LinearMap.mem_ker] at hy ⊢; rw [hf, hy, map_zero]) with h | h
    · exact h
    · exfalso
      have : d0 ∈ LinearMap.ker f := by rw [h]; exact Submodule.mem_top
      exact hf0 this
  obtain ⟨π, hπ⟩ := quot_of_ker (maxSub X d0) hmaxs p1
    (surj_of_gen p1 hp1 (x0 := d0) (by rw [hp1d]; exact hvg)) hp1
    (hker p1 hp1 (by rw [hp1d]; exact hv.1))
  obtain ⟨π', hπ'⟩ := quot_of_ker (maxSub X d0) hmaxs p2
    (surj_of_gen p2 hp2 (x0 := d0) (by rw [hp2d]; exact hvg')) hp2
    (hker p2 hp2 (by rw [hp2d]; exact hv'.1))
  have hn0 : mk d0 ≠ 0 := fun h => hmax0 (qmap_eq_zero.1 h)
  refine ⟨N, π, π', hπ, hπ', ⟨nontrivial_of_ne (mk d0) 0 hn0, fun L hL' => ?_⟩, fun T hT => ?_⟩
  · rcases le_max_or_top hgen (U := L.comap mk) (fun Z y hy => by
        rw [Submodule.mem_comap] at hy ⊢; rw [hmk]; exact hL' Z _ hy) with h | h
    · left; rw [eq_bot_iff]; intro n hn
      obtain ⟨d, rfl⟩ := qmap_surj X (maxSub X d0) hmaxs n
      rw [Submodule.mem_bot]
      exact qmap_eq_zero.2 (h hn)
    · right; rw [eq_top_iff]; intro n _
      obtain ⟨d, rfl⟩ := qmap_surj X (maxSub X d0) hmaxs n
      have : d ∈ L.comap mk := by rw [h]; exact Submodule.mem_top
      exact this
  · have hTe : ∀ Z y, T (N.act Z y) = N.act Z (T y) := fun Z y => LinearMap.congr_fun (hT Z) y
    have hn0w : mk d0 ∈ hwSub N.act Λ := map_hw mk hmk hd0.2
    have hTn : T (mk d0) ∈ hwSub N.act Λ := map_hw T hTe hn0w
    obtain ⟨d1, hd1⟩ := qmap_surj X (maxSub X d0) hmaxs (T (mk d0))
    obtain ⟨W, hW, hd1W, hWs⟩ := X.kfin d1
    haveI := hW
    obtain ⟨u, hu, hgu⟩ := hw_lift hL X.wts mk hmk hWs hd1W (by
      show mk d1 ∈ hwSub N.act Λ
      rw [show mk d1 = T (mk d0) from hd1]; exact hTn)
    obtain ⟨c, rfl⟩ := hone u hu
    refine ⟨c, ?_⟩
    have hTc : T (mk d0) = c • mk d0 := by
      rw [← show mk d1 = T (mk d0) from hd1, ← hgu, map_smul]
    have hK : genSub X.act {d0} ≤ (LinearMap.ker (T - c • LinearMap.id)).comap mk := by
      refine gen_le _ ?_ ?_
      · rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, hTc, sub_self]
      · intro Z y hy
        rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at hy ⊢
        rw [hmk, hTe, ← map_smul, ← map_sub, hy, map_zero]
    apply LinearMap.ext; intro n
    obtain ⟨d, rfl⟩ := qmap_surj X (maxSub X d0) hmaxs n
    have := hK (by rw [hgen]; exact Submodule.mem_top : d ∈ genSub X.act {d0})
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
end GlobalTheory.CommonQuot
