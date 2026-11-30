-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.exact1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:59.65252+00:00
-- url     : https://prove2.me/submissions/60419f27-5cee-44ec-a868-8c87c8b05beb

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_d9.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
import Theorems.hex_26.hex_91.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_sub
import Theorems.hex_08.hex_5e.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_zero
import Theorems.hex_f5.hex_04.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_w
import Theorems.hex_db.hex_88.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zpb_coe
import Theorems.hex_ae.hex_33.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_hpb_mk
import Theorems.hex_31.hex_96.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zero_iff
import Theorems.hex_74.hex_31.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_mk_eq_of
import Theorems.hex_ef.hex_29.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_glue_cocycle
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution {i : A ⟶ B} {l r : B ⟶ D} (h : Good i l r I) (n : ℤ) :
    Function.Exact ((hpb l I n).comp (hpb r I n).ker.subtype) (hpb i I n) := by
  intro y
  obtain ⟨β, rfl⟩ := y.mk_surjective
  constructor
  · intro hy
    rw [hpb_mk, zero_iff (n - 1) (by omega)] at hy
    obtain ⟨α, hα⟩ := hy
    obtain ⟨c, hc⟩ := h.surj (n - 1) α
    obtain ⟨b, hl, hr⟩ := glue_cocycle h (β.1 - δ (n - 1) n c) 0
      (by rw [δ_sub, δ_δ, Cocycle.δ_eq_zero, sub_zero]) (δ_zero _ _)
      (by rw [pb_sub, ← pb_δ, hc, hα, zpb_coe, sub_self, pb_zero])
    refine ⟨⟨CohomologyClass.mk b, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker, hpb_mk]
      have : zpb r b = 0 := Cocycle.ext (by rw [zpb_coe, hr]; rfl)
      rw [this, CohomologyClass.mk_zero]
    · change hpb l I n (CohomologyClass.mk b) = _
      rw [hpb_mk]
      exact mk_eq_of (n - 1) (by omega) _ _ (-c) (by rw [zpb_coe, hl, δ_neg]; abel)
  · rintro ⟨⟨x, hx⟩, hxy⟩
    rw [← hxy]
    obtain ⟨b, rfl⟩ := x.mk_surjective
    rw [AddMonoidHom.mem_ker, hpb_mk] at hx
    change hpb i I n (hpb l I n (CohomologyClass.mk b)) = 0
    rw [hpb_mk, hpb_mk]
    have : zpb i (zpb l b) = zpb i (zpb r b) := Cocycle.ext (by simp only [zpb_coe]; exact pb_w h.w _)
    rw [this, ← hpb_mk, hx, map_zero]
end LateralTheory.CohomologicalPurity.Bd.ExactPf
