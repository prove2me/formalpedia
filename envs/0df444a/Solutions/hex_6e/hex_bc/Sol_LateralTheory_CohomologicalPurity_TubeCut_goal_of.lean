-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:16.3012+00:00
-- url     : https://prove2.me/submissions/18dd77e5-637a-4f46-bf8c-4d8618515104

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Theorems.hex_dc.hex_fb.Thm_LateralTheory_CohomologicalPurity_TubeCut_Sys_cocAff
import Theorems.hex_58.hex_4b.Thm_LateralTheory_CohomologicalPurity_TubeCut_exc_comp
import Theorems.hex_68.hex_55.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_comp
import Theorems.hex_b6.hex_12.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_iso
import Theorems.hex_47.hex_ec.Thm_LateralTheory_CohomologicalPurity_TubeCut_abvRel_abvMap
import Theorems.hex_79.hex_2c.Thm_LateralTheory_CohomologicalPurity_TubeCut_map_aug


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
attribute [instance] Sys.ord
variable {d : ℕ}
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hH : LeafHens) (hC : LeafChart) (fst : LeafFstHoc) (rel : LeafRelHoc) (exc : LeafExcHoc) (prd : LeafPrdHoc)
    (loc : LeafLoc) (locExc : LeafLocExc) (lf : LeafLocFst) (li : LeafLocIso) (lh : LeafLocHen) (lp : LeafLocPrd)
    (ref : LeafRefine) : LeafTube := by
  intro hyp d
  obtain ⟨H⟩ := hH
  have hyp' := hyp
  obtain ⟨a1, -, a3, -, -, -, -, -, -, -, -, e1⟩ := hyp'
  have ok : ∀ (P : SP d) (S : Sys P) (q : ℕ) [NeZero q], IsUnit (q : Γ(P.X, ⊤)) →
      (∀ i, Eqv _ (pullback.fst (S.π H) (sch.map P.ι)) (tw q i)) ∧ (∀ i, Eqv _ (pullback.snd (S.π H) (sch.map P.ι)) (tw q i)) ∧
      Exc q (abvMap P.U (S.π H)) ∧ Prd q P.U (S.π H) (fcl d q P) := by
    intro P S q _ hq
    have L : Loc (aug _ S.cocAff) := loc S.J S.aff P.X (fun j => (S.V j).2.fromSpec) (fun j => (S.V j).2.isOpenImmersion_fromSpec)
      (fun x => by
        obtain ⟨j, h⟩ := S.cov x
        exact ⟨j, (S.V j).2.range_fromSpec.ge h⟩)
      (fun x j k hj hk => by
        obtain ⟨l, h, h', h''⟩ := S.dir x j k ((S.V j).2.range_fromSpec.le hj) ((S.V k).2.range_fromSpec.le hk)
        exact ⟨l, h, h', (S.V l).2.range_fromSpec.ge h''⟩) S.cocAff
    have hj : ∀ j, (Functor.whiskerRight (S.toAff H) yoneda).app j ≫ yoneda.map (S.V j).2.fromSpec =
        yoneda.map (hensTo H P (S.V j)) := fun j => (yoneda.map_comp _ _).symm
    have hj' := fun j => (disc.map_comp _ _).symm.trans (congrArg disc.map (hj j))
    have hg := map_aug _ _ _ (S.cocHen H) S.cocAff hj
    refine ⟨fun i => fst a3 _ _ _ _ _ _ (yoneda.map P.ι) _ (S.cocHen H) fun j => lf e1 H d P (S.V j) q hq i, fun i => ?_, ?_,
      prd hyp q _ _ _ P.U _ (S.cocHen H) _ _ _ fun j => lp hyp H d P (S.V j) q hq (S.good j)⟩
    · have e : pullback.snd (S.π H) (sch.map P.ι) =
          pbRel (sch.map P.ι) _ _ _ hg ≫ pullback.snd (aug _ S.cocAff) (sch.map P.ι) :=
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
      rw [e]
      refine eqv_comp (rel a3 _ _ _ _ _ _ _ _ (yoneda.map P.ι) _ _ (S.cocHen H) S.cocAff hj' hg fun j => ?_) fun n => ?_
      · exact @eqv_iso _ _ _ _ _ (li H d P (S.V j) (hj' j)) _
      · exact @a1 _ _ _ _ _ (L _ _ P.ι) _ n
    · rw [← abvRel_abvMap P.U _ _ _ hg]
      exact exc_comp q (exc a3 q _ _ _ _ _ P.U _ _ (S.cocHen H) S.cocAff hj' hg
        fun j => lh hyp H d P (S.V j) q hq (S.good j).1 (hj' j)) (locExc a1 q _ _ _ _ L)
  refine ⟨fun P => ⟨_, (Sys.all hC P).π H, ok P _⟩, fun P' P φ => ?_⟩
  obtain ⟨S', a, b, ha, hb⟩ := ref hC H d P' P φ
  exact ⟨⟨_, S'.π H, ok P' S'⟩, a, b, ha, hb⟩
end LateralTheory.CohomologicalPurity.TubeCut
