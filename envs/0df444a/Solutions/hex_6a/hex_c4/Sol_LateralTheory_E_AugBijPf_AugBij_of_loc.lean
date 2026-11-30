-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.AugBij_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:29.250962+00:00
-- url     : https://prove2.me/submissions/f83fe2e4-e284-4b84-a30d-43623714ad55

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Theorems.hex_b4.hex_f6.Thm_LateralTheory_E_AugBijPf_unit_res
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
theorem _root_.solution (hS : Sep) (hG : Glue) (hSu : LocSurj) (hI : LocInj) : LateralTheory.E.TateTwistZeroAugmentationBijective.AugBij := by
  intro q φ hnat hgen
  have inj : ∀ T : Scheme.{0}, IsUnit (q : Γ(T, ⊤)) → Function.Injective (φ T) := by
    intro T hT
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨ι, V, g, he, hs, h0⟩ := hI q φ hnat hgen T hT x hx
    exact hS _ _ T ι V g he hs x 0 (fun i => by rw [h0 i]; exact (map_zero ((tw q 0).obj.map (g i).op).hom).symm)
  intro T hT
  refine ⟨inj T hT, fun f => ?_⟩
  obtain ⟨ι, V, g, he, hs, hy⟩ := hSu q φ hnat hgen T hT f
  choose y hy using hy
  obtain ⟨z, hz⟩ := hG _ _ T ι V g he hs y (fun i j => by
    apply inj _ (unit_res (pullback.fst (g i) (g j) ≫ g i) hT)
    rw [hnat, hnat, hy i, hy j]
    ext t
    simp only [LocallyConstant.coe_comap, Function.comp_apply]
    erw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    rfl)
  refine ⟨z, ?_⟩
  ext t
  obtain ⟨i, v, rfl⟩ := hs t
  have := congrArg (fun k : LocallyConstant (V i) (ZMod q) => k v) ((hnat (g i) z).symm.trans ((congrArg (φ (V i)) (hz i)).trans (hy i)))
  simpa using this
end LateralTheory.E.AugBijPf
