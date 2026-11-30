-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.exists_dual_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:48:28.700143+00:00
-- url     : https://prove2.me/submissions/992f266a-6453-4b6e-aded-f4c02cd2f01f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_4a.hex_f2.Thm_GlobalTheory_LoopC_RowSplit_exists_proj
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_LoopC_RowSplit_hsym
import Theorems.hex_24.hex_17.Thm_GlobalTheory_LoopC_RowSplit_hsmul
import Theorems.hex_d3.hex_0f.Thm_GlobalTheory_LoopC_RowSplit_exists_rep
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_LoopC_RowSplit_star_int
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_LoopC_RowSplit_mem_unimod
import Theorems.hex_c9.hex_3a.Thm_GlobalTheory_LoopC_RowSplit_StarStable_mul
import Theorems.hex_1c.hex_b3.Thm_GlobalTheory_LoopC_RowSplit_mem_inv
import Theorems.hex_15.hex_a9.Thm_GlobalTheory_LoopC_RowSplit_smul_mem_idSpan
import Theorems.hex_29.hex_e1.Thm_GlobalTheory_LoopC_RowSplit_osmul
import Theorems.hex_38.hex_70.Thm_GlobalTheory_LoopC_RowSplit_IsHyp_fe
import Theorems.hex_a6.hex_37.Thm_GlobalTheory_LoopC_RowSplit_pair_idSpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_exists_integer_add_star_eq_one_of_isCMUnram
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
theorem _root_.solution (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) {e f : Fin r → S.V} (h : IsHyp e f) {z : S.V}
    (hez : ∀ a, S.hT (e a) z = 0) (hfz : ∀ a, S.hT (f a) z = 0)
    {B : Fin r → FI E} (h0 : ∀ a, B a ≠ 0) (hB : ∀ a, StarStable (B a))
    {Λ : Submodule (𝓞 E) S.V} (hl : Submodule.IsLattice E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hz : z ∈ Λ)
    (hX : Λ ⊓ toO S (Submodule.span E (Set.range e)) = idSpan (fun a => (B a)⁻¹) e)
    (hprim : ∀ (c : E), ∀ x ∈ Submodule.span E (Set.range e), x + c • z ∈ Λ → ∃ o : 𝓞 E, (o : E) = c) :
    ∃ f' : Fin r → S.V, IsHyp e f' ∧ (∀ a, S.hT (f' a) z = 0) ∧ ∀ a, ∀ β ∈ B a, β • f' a ∈ Λ := by
  obtain ⟨t, ht⟩ := GlobalTheory.exists_integer_add_star_eq_one_of_isCMUnram E hE
  obtain ⟨P, hPU, hPid, hPL⟩ := exists_proj Λ hl.fg hl.span_eq_top
    (Submodule.span E (Set.range e) ⊔ Submodule.span E {z})
  choose g hg using fun a => exists_rep (S := S) (S.hT (f a) ∘ₗ P)
  have hge : ∀ a b, S.hT (g a) (e b) = if a = b then 1 else 0 := by
    intro a b
    rw [hg, LinearMap.comp_apply, hPid _ (Submodule.mem_sup_left (Submodule.subset_span ⟨b, rfl⟩)), h.fe]
  have heg : ∀ a b, S.hT (e a) (g b) = if a = b then 1 else 0 := by
    intro a b
    rw [← hsym, hge]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  have hgz : ∀ a, S.hT (g a) z = 0 := by
    intro a
    rw [hg, LinearMap.comp_apply, hPid _ (Submodule.mem_sup_right (Submodule.subset_span rfl)), hfz]
  have hgL : ∀ a, ∀ β ∈ B a, β • g a ∈ Λ := by
    intro a β hβ
    rw [mem_unimod hu]
    intro y hy
    rw [← hsym, hsmul, hg, LinearMap.comp_apply]
    apply star_int
    obtain ⟨x, hx, w, hw, hxw⟩ := Submodule.mem_sup.1 (hPU y)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hm : x + c • z ∈ Λ := hxw ▸ hPL y hy
    obtain ⟨o, rfl⟩ := hprim c x hx hm
    have hxL : x ∈ Λ := by
      have := Λ.sub_mem hm (Λ.smul_mem o hz)
      rwa [osmul, add_sub_cancel_right] at this
    rw [← hxw, map_add, map_smul, hfz, smul_zero, add_zero]
    exact pair_idSpan h h0 (hX ▸ ⟨hxL, hx⟩) a (hB a β hβ)
  refine ⟨fun b => g b - ∑ a, ((t : E) * S.hT (g a) (g b)) • e a, ⟨h.1, fun a b => ?_, fun a b => ?_⟩,
    fun a => ?_, fun b β hβ => ?_⟩
  · simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, hsmul, map_smul, h.1, hge, heg,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, star_mul, hsym]
    linear_combination (-(S.hT (g a) (g b))) * ht
  · simp only [map_sub, map_sum, map_smul, h.1, heg, smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero]
  · simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, hsmul, hez, hgz, mul_zero,
      Finset.sum_const_zero, sub_zero]
  · rw [smul_sub, Finset.smul_sum]
    refine Λ.sub_mem (hgL b β hβ) (Λ.sum_mem fun a _ => ?_)
    rw [smul_smul]
    have : (β * ((t : E) * S.hT (g a) (g b))) • e a ∈ idSpan (fun a => (B a)⁻¹) e := by
      apply smul_mem_idSpan
      rw [mem_inv (h0 a)]
      intro y hy
      have h1 := (mem_unimod hu _).1 (hgL b β hβ) _ (hgL a _ (hB a y hy))
      rw [hsmul, star_star, map_smul, smul_eq_mul] at h1
      have h2 := t.isIntegral_coe.mul h1
      have e1 : β * ((t : E) * S.hT (g a) (g b)) * y = (t : E) * (y * (β * S.hT (g a) (g b))) := by ring
      rw [e1]
      exact h2
    rw [← hX] at this
    exact this.1
end GlobalTheory.LoopC.RowSplit
