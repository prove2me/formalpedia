-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.surj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:56.66549+00:00
-- url     : https://prove2.me/submissions/61c5dde2-7b61-4a93-8509-dfb2ecd3eb5a

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_7f.hex_d4.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_sec_injective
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) [Mono φ] {U : Scheme.{0}}
    (s : Sec G U) (hs : Presheaf.imageSieve φ.hom s ∈ Scheme.etaleTopology U) :
    ∃ t : Sec F U, Sec.map φ t = s := by
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget Scheme.etaleTopology F.obj (forget _)).1 F.cond)
  have hG := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget Scheme.etaleTopology G.obj (forget _)).1 G.cond)
  let x : Presieve.FamilyOfElements (F.obj ⋙ forget _) (Presheaf.imageSieve φ.hom s).arrows :=
    fun V f hf => Presheaf.localPreimage φ.hom s f hf
  have hx : x.Compatible := by
    intro Y1 Y2 Z g1 g2 f1 f2 h1 h2 w
    apply sec_injective φ Z
    have e1 := NatTrans.naturality_apply φ.hom g1.op (x f1 h1)
    have e2 := NatTrans.naturality_apply φ.hom g2.op (x f2 h2)
    dsimp only [Functor.comp_map] at *
    show φ.hom.app _ (F.obj.map g1.op (x f1 h1)) = φ.hom.app _ (F.obj.map g2.op (x f2 h2))
    rw [e1, e2]
    simp only [x, Presheaf.app_localPreimage]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, w]
  obtain ⟨t, ht, -⟩ := hF _ hs x hx
  refine ⟨t, ?_⟩
  apply (hG _ hs).isSeparatedFor.ext
  intro V f hf
  dsimp only [Functor.comp_map]
  have e := NatTrans.naturality_apply φ.hom f.op t
  show G.obj.map f.op (φ.hom.app _ t) = G.obj.map f.op s
  rw [← e]
  have := ht f hf
  refine (congrArg (φ.hom.app (op V)) this).trans ?_
  exact Presheaf.app_localPreimage φ.hom s f hf
end LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
