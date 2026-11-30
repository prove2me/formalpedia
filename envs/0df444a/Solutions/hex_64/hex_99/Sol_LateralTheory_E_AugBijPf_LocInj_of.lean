-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.LocInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:25.5724+00:00
-- url     : https://prove2.me/submissions/c31bb4d9-6c74-410c-ba5c-3eb13833dd9f

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Theorems.hex_02.hex_59.Thm_LateralTheory_E_AugBijPf_res_comp
import Theorems.hex_30.hex_56.Thm_LateralTheory_E_AugBijPf_secEq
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution (hR : Root) (hL : SecLoc) (hE : GenEq) : LocInj := by
  intro q φ hnat hgen T hT x hx
  obtain ⟨W, h, he, hs, ⟨ζ⟩⟩ := hR q T hT
  obtain ⟨ι, V, g, hge, hgs, ha⟩ := hL (ZMod q) (twF q 0) W (Sec.res h x)
  choose a ha using ha
  refine ⟨{i // Nonempty (V i)}, fun i => V i.1, fun i => g i.1 ≫ h, fun i => by haveI := hge i.1; haveI := he; infer_instance,
    ?_, ?_⟩
  · intro t
    obtain ⟨w, rfl⟩ := hs t
    obtain ⟨i, v, rfl⟩ := hgs w
    exact ⟨⟨i, ⟨v⟩⟩, v, by rw [Scheme.Hom.comp_apply]⟩
  · rintro ⟨i, ⟨v⟩⟩
    obtain ⟨m, hm⟩ := secEq hE (ζ.map (g i).appTop.hom) (a i)
    have hx' : Sec.res (g i ≫ h) x = m • twGen 0 (ζ.map (g i).appTop.hom) :=
      (res_comp (g i) h x).symm.trans ((ha i).trans hm)
    have h0 : φ (V i) (Sec.res (g i ≫ h) x) = 0 := by rw [hnat, hx]; rfl
    rw [hx', map_zsmul, hgen] at h0
    have h3 : (m : ZMod q) = 0 := by
      have := congrArg (fun k : LocallyConstant (V i) (ZMod q) => k v) h0
      change m • (1 : ZMod q) = 0 at this
      rwa [zsmul_eq_mul, mul_one] at this
    show Sec.res (g i ≫ h) x = 0
    rw [hx', ← Int.cast_smul_eq_zsmul (ULift.{1} (ZMod q))]
    have h4 : ((m : ULift.{1} (ZMod q))) = 0 := by apply ULift.ext; simpa using h3
    rw [h4, zero_smul]
end LateralTheory.E.AugBijPf
