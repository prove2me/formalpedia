-- Prove2me | solution 1 for LateralTheory.E.LeafSqPf.LeafSq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:37:15.285252+00:00
-- url     : https://prove2.me/submissions/71b8ba37-c3c3-4be8-9c91-25682300e715

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Theorems.hex_81.hex_8c.Thm_LateralTheory_E_LeafSqPf_sq_comm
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSqPf
namespace LateralTheory.E.LeafSqPf
theorem _root_.solution (hFree : LeafSqFree) : LeafSq := by
  intro R _ U E' E f _ g h1 h2 n
  by_cases h : ∃ p : ℕ, ComplexShape.embeddingDownNat.f p = n
  · obtain ⟨p, hp⟩ := h
    have hpb : IsPullback ((pullback.fst f g).app (op (SimplexCategory.mk p)))
        ((pullback.snd f g).app (op (SimplexCategory.mk p)))
        (f.app (op (SimplexCategory.mk p))) (g.app (op (SimplexCategory.mk p))) :=
      (IsPullback.of_hasPullback f g).map ((evaluation _ _).obj (op (SimplexCategory.mk p)))
    have : Mono (f.app (op (SimplexCategory.mk p))) := (NatTrans.mono_iff_mono_app f).1 ‹_› _
    have key := hFree R _ _ _ _ hpb (fun T y => h1 p T y) (fun T a b hab => h2 p T a b hab)
    show IsPushout (HomologicalComplex.extendMap ((chainsN R).map (pullback.snd f g)) ComplexShape.embeddingDownNat |>.f n)
      (HomologicalComplex.extendMap ((chainsN R).map (pullback.fst f g)) ComplexShape.embeddingDownNat |>.f n)
      (HomologicalComplex.extendMap ((chainsN R).map g) ComplexShape.embeddingDownNat |>.f n)
      (HomologicalComplex.extendMap ((chainsN R).map f) ComplexShape.embeddingDownNat |>.f n)
    rw [HomologicalComplex.extendMap_f _ _ hp, HomologicalComplex.extendMap_f _ _ hp,
      HomologicalComplex.extendMap_f _ _ hp, HomologicalComplex.extendMap_f _ _ hp]
    refine key.of_iso (HomologicalComplex.extendXIso ((chainsN R).obj (pullback f g)) _ hp).symm
      (HomologicalComplex.extendXIso ((chainsN R).obj E') _ hp).symm
      (HomologicalComplex.extendXIso ((chainsN R).obj U) _ hp).symm
      (HomologicalComplex.extendXIso ((chainsN R).obj E) _ hp).symm ?_ ?_ ?_ ?_ <;>
      exact (Iso.inv_hom_id_assoc _ _).symm
  · simp only [not_exists] at h
    have hz : ∀ X : Spc, IsZero (((chains R).obj X).X n) := fun X =>
      HomologicalComplex.isZero_extend_X ((chainsN R).obj X) ComplexShape.embeddingDownNat n h
    have := (hz _).isIso (hz _) (((chains R).map (pullback.snd f g)).f n)
    have := (hz _).isIso (hz _) (((chains R).map f).f n)
    exact IsPushout.of_horiz_isIso ⟨sq_comm R f g n⟩
end LateralTheory.E.LeafSqPf
