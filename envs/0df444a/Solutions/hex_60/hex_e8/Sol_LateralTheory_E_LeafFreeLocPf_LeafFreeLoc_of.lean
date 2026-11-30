-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.LeafFreeLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:57:41.66187+00:00
-- url     : https://prove2.me/submissions/0b405004-f2d4-44bc-85cf-0f3c30af4d49

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf
import Theorems.hex_74.hex_ef.Thm_LateralTheory_E_LeafFreeLocPf_etLoc_top
import Theorems.hex_d3.hex_5a.Thm_LateralTheory_E_LeafFreeLocPf_etLoc_and
import Theorems.hex_f6.hex_78.Thm_LateralTheory_E_LeafFreeLocPf_etLoc_mono
import Theorems.hex_3b.hex_30.Thm_LateralTheory_E_LeafFreeLocPf_alg
import Theorems.hex_b5.hex_8a.Thm_LateralTheory_E_LeafFreeLocPf_mapApp
import Theorems.hex_da.hex_b2.Thm_LateralTheory_E_LeafFreeLocPf_natP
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf
namespace LateralTheory.E.LeafFreeLocPf
theorem _root_.solution (_hRel : LeafRel) : LeafFreeLoc := by
  intro R _ P U E' E fst snd f _ g hpb h1 h2
  have hinj : ∀ V : Scheme.{0}, Function.Injective (f.app (op V)) := fun V =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance (op V))
  have hex : ∀ (V : Scheme.{0}) (u : U.obj (op V)) (a : E'.obj (op V)), f.app (op V) u = g.app (op V) a →
      ∃ p, fst.app (op V) p = u ∧ snd.app (op V) p = a :=
    fun V u a h => Types.exists_of_isPullback (hpb.map ((evaluation _ _).obj (op V))) u a h
  refine ⟨?_, ?_⟩
  · show ∀ (T : Scheme.{0}) (z : ULift (E.obj (op T)) →₀ ULift R), EtLoc T fun V k =>
      ∃ (x : ULift (E'.obj (op V)) →₀ ULift R) (y : ULift (U.obj (op V)) →₀ ULift R),
        Finsupp.mapDomain (fun x : ULift (E'.obj (op V)) => ULift.up (g.app (op V) x.down)) x +
          Finsupp.mapDomain (fun x : ULift (U.obj (op V)) => ULift.up (f.app (op V) x.down)) y =
        Finsupp.mapDomain (fun x : ULift (E.obj (op T)) => ULift.up (E.map k.op x.down)) z
    intro T z
    induction z using Finsupp.induction_linear with
    | zero => exact etLoc_top fun V k => ⟨0, 0, by simp⟩
    | add p q hp hq =>
      exact etLoc_mono (etLoc_and hp hq) fun V k ⟨⟨x1, y1, e1⟩, ⟨x2, y2, e2⟩⟩ =>
        ⟨x1 + x2, y1 + y2, by
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, ← e1, ← e2]; abel⟩
    | single a r =>
      refine etLoc_mono (h1 T a.down) fun V k hk => ?_
      rcases hk with ⟨u, hu⟩ | ⟨b, hb⟩
      · refine ⟨0, Finsupp.single (ULift.up u) r, ?_⟩
        rw [Finsupp.mapDomain_zero, zero_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hu]
      · refine ⟨Finsupp.single (ULift.up b) r, 0, ?_⟩
        rw [Finsupp.mapDomain_zero, add_zero, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hb]
  · intro T x y hxy
    let D : Submodule (ULift R) (ULift (E'.obj (op T)) →₀ ULift R) :=
      { carrier := {x | EtLoc T fun V k => ∃ w : ULift (P.obj (op V)) →₀ ULift R,
          Finsupp.mapDomain (fun x : ULift (P.obj (op V)) => ULift.up (snd.app (op V) x.down)) w =
            Finsupp.mapDomain (fun x : ULift (E'.obj (op T)) => ULift.up (E'.map k.op x.down)) x}
        zero_mem' := etLoc_top fun V k => ⟨0, by rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]⟩
        add_mem' := fun {a b} ha hb => etLoc_mono (etLoc_and ha hb) fun V k ⟨⟨w1, e1⟩, ⟨w2, e2⟩⟩ =>
          ⟨w1 + w2, by rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, e1, e2]⟩
        smul_mem' := fun c a ha => etLoc_mono ha fun V k ⟨w, e⟩ =>
          ⟨c • w, by rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, e]⟩ }
    have hxD : x ∈ D := by
      refine alg (fun a : ULift (E'.obj (op T)) => ULift.up (g.app (op T) a.down))
        (fun u : ULift (U.obj (op T)) => ULift.up (f.app (op T) u.down)) D ?_ ?_ x (-y) ?_
      · rintro a ⟨u, hu⟩
        obtain ⟨p, -, hp2⟩ := hex T u.down a.down (congrArg ULift.down hu)
        refine etLoc_top fun V k => ⟨Finsupp.single (ULift.up (P.map k.op p)) 1, ?_⟩
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← hp2, NatTrans.naturality_apply]
      · intro a b hab
        have hab' : g.app (op T) a.down = g.app (op T) b.down := congrArg ULift.down hab
        show EtLoc T fun V k => ∃ w : ULift (P.obj (op V)) →₀ ULift R,
          Finsupp.mapDomain (fun x : ULift (P.obj (op V)) => ULift.up (snd.app (op V) x.down)) w =
            Finsupp.mapDomain (fun x : ULift (E'.obj (op T)) => ULift.up (E'.map k.op x.down))
              (Finsupp.single a 1 - Finsupp.single b 1)
        refine etLoc_mono (h2 T a.down b.down hab') fun V k hk => ?_
        rcases hk with he | ⟨u, hu⟩
        · refine ⟨0, ?_⟩
          rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
          simp only [he, sub_self]
        · have ga : f.app (op V) u = g.app (op V) (E'.map k.op a.down) := by
            rw [hu, NatTrans.naturality_apply]
          have gb : f.app (op V) u = g.app (op V) (E'.map k.op b.down) := by
            rw [hu, hab', NatTrans.naturality_apply]
          obtain ⟨pa, -, hpa⟩ := hex V u _ ga
          obtain ⟨pb, -, hpb'⟩ := hex V u _ gb
          refine ⟨Finsupp.single (ULift.up pa) 1 - Finsupp.single (ULift.up pb) 1, ?_⟩
          rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_sub]
          simp only [Finsupp.mapDomain_single, hpa, hpb']
      · change (((freeP R).map g).app (op T)).hom x = (((freeP R).map f).app (op T)).hom (-y)
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left hxy
    refine etLoc_mono hxD fun V k hV => ?_
    obtain ⟨w0, hw0⟩ := hV
    obtain ⟨w, hw'⟩ : ∃ w : ((freeP R).obj P).obj (op V),
        (((freeP R).map snd).app (op V)).hom w = (((freeP R).obj E').map k.op).hom x :=
      ⟨w0, hw0⟩
    refine ⟨w, hw', ?_⟩
    have hfi : Function.Injective (fun v : ULift (U.obj (op V)) => ULift.up (f.app (op V) v.down)) :=
      fun a b h => ULift.ext _ _ (hinj V (congrArg ULift.down h))
    have fInj : Function.Injective (((freeP R).map f).app (op V)).hom := by
      intro a b h
      rw [mapApp, mapApp] at h
      exact Finsupp.mapDomain_injective hfi h
    have commP : ∀ w : ((freeP R).obj P).obj (op V),
        (((freeP R).map f).app (op V)).hom ((((freeP R).map fst).app (op V)).hom w) =
          (((freeP R).map g).app (op V)).hom ((((freeP R).map snd).app (op V)).hom w) := by
      intro w
      have := congrArg (fun φ => ((freeP R).map φ).app (op V)) hpb.w
      simp only [Functor.map_comp, NatTrans.comp_app] at this
      exact congrArg (fun m => m.hom w) this
    have hg : (((freeP R).map g).app (op T)).hom x = -(((freeP R).map f).app (op T)).hom y :=
      eq_neg_of_add_eq_zero_left hxy
    apply fInj
    rw [commP, hw', natP, hg, map_neg, map_neg, natP]
end LateralTheory.E.LeafFreeLocPf
