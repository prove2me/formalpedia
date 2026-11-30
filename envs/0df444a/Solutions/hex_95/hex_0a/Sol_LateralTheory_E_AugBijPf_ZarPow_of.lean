-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.ZarPow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:44.323869+00:00
-- url     : https://prove2.me/submissions/0aaee9db-350f-4658-b016-0627a097d219

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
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
theorem _root_.solution (hL : LocPow) : ZarPow := by
  intro q U ξ ζ u
  obtain ⟨a, ha⟩ := hL q (U.presheaf.stalk u) (ξ.map (U.presheaf.germ ⊤ u trivial).hom) (ζ.map (U.presheaf.germ ⊤ u trivial).hom)
  have h : U.presheaf.germ ⊤ u trivial ξ.1 = U.presheaf.germ ⊤ u trivial (ζ.1 ^ (a : ZMod q).val) := by
    rw [map_pow]; exact ha
  obtain ⟨W, hW, i1, i2, he⟩ := U.presheaf.germ_eq (U := ⊤) (V := ⊤) u trivial trivial _ _ h
  refine ⟨W, a, hW, ?_⟩
  show (Scheme.Opens.ι (X := U) W).appTop.hom ξ.1 = ((Scheme.Opens.ι (X := U) W).appTop.hom ζ.1) ^ _
  rw [← map_pow, Scheme.Opens.ι_appTop]
  have hle : (Scheme.Opens.ι (X := U) W) ''ᵁ ⊤ ≤ W := by simp
  have := congrArg (U.presheaf.map (homOfLE hle).op).hom he
  simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp] at this
  exact (congrArg (fun k => (U.presheaf.map (Quiver.Hom.op k)).hom ξ.1) (Subsingleton.elim _ _)).trans
    (this.trans (congrArg (fun k => (U.presheaf.map (Quiver.Hom.op k)).hom (ζ.1 ^ (a : ZMod q).val)) (Subsingleton.elim _ _)))
end LateralTheory.E.AugBijPf
