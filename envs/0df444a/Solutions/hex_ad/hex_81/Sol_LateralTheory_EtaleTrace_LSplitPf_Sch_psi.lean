-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LSplitPf.Sch.psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:40.234727+00:00
-- url     : https://prove2.me/submissions/5f1e18bb-fb0b-4c70-a6d2-74fd505a2123

import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
import Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
import Theorems.hex_5a.hex_eb.Thm_LateralTheory_EtaleTrace_LSplitPf_Sch_cov
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_a6.hex_2e.Thm_LateralTheory_EtaleTrace_ltwo_fm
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSplitPf LateralTheory.EtaleTrace.LSplitPf.Sch
namespace LateralTheory.EtaleTrace.LSplitPf.Sch
theorem _root_.solution (R : Type) [CommRing R] {X : Scheme.{0}} (O1 O2 : X.Opens) (hcov : O1 ⊔ O2 = ⊤) (G : Shv R)
    (ψ : (freeP R).obj (yoneda.obj X) ⟶ G.val)
    (hi : (freeP R).map (yoneda.map O1.ι) ≫ ψ = 0) (hj : (freeP R).map (yoneda.map O2.ι) ≫ ψ = 0) : ψ = 0 := by
  let s := (ψ.app (op X)).hom (ModuleCat.freeMk (ULift.up (𝟙 X)))
  have nat : ∀ (T : Scheme.{0}) (t : T ⟶ X),
      (ψ.app (op T)).hom (ModuleCat.freeMk (ULift.up t)) = (G.val.map t.op).hom s := by
    intro T t
    have h := congrArg (fun φ => φ.hom (ModuleCat.freeMk (ULift.up (𝟙 X)))) (ψ.naturality t.op)
    change (ψ.app (op T)).hom (((ModuleCat.free (ULift.{1} R)).map (uliftFunctor.map ((yoneda.obj X).map t.op))).hom
      (ModuleCat.freeMk (ULift.up (𝟙 X)))) = _ at h
    erw [LateralTheory.EtaleTrace.ltwo_fm] at h
    simp at h
    exact h
  have hz : ∀ {Y : Scheme.{0}} (f : Y ⟶ X), (freeP R).map (yoneda.map f) ≫ ψ = 0 → (G.val.map f.op).hom s = 0 := by
    intro Y f hf
    rw [← nat]
    have h := congrArg (fun φ => (φ.app (op Y)).hom (ModuleCat.freeMk (ULift.up (𝟙 Y)))) hf
    change (ψ.app (op Y)).hom (((ModuleCat.free (ULift.{1} R)).map (uliftFunctor.map ((yoneda.map f).app (op Y)))).hom
      (ModuleCat.freeMk (ULift.up (𝟙 Y)))) = 0 at h
    erw [LateralTheory.EtaleTrace.ltwo_fm] at h
    simpa using h
  have hs : s = 0 := by
    have key : ModuleCat.ofHom (LinearMap.toSpanSingleton (ULift.{1} R) _ s) = 0 := by
      refine Presheaf.IsSheaf.hom_ext_ofArrows G.cond _ (cov O1 O2 hcov) (fun b => ?_)
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      cases b
      · simpa using hz O2.ι hj
      · simpa using hz O1.ι hi
    simpa using congrArg (fun φ => φ.hom 1) key
  refine NatTrans.ext (funext fun T => ModuleCat.free_hom_ext (fun x => ?_))
  obtain ⟨t⟩ := x
  erw [nat T.unop t, hs]
  simp
  rfl
end LateralTheory.EtaleTrace.LSplitPf.Sch
