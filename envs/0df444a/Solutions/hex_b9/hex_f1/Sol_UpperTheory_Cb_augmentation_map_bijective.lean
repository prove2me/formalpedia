-- Prove2me | solution 1 for UpperTheory.Cb.augmentation_map_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:48.476683+00:00
-- url     : https://prove2.me/submissions/84894f79-1270-4545-87bb-7b2e406a4f1c

import Mathlib
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnity
import Definitions.hex_f6.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_AugmentationMapBijective
import Theorems.hex_00.hex_ef.Thm_GlobalTheory_EtC_PrimLoc_adjoinRoot_surj
import Theorems.hex_fb.hex_c6.Thm_GlobalTheory_EtC_PrimLoc_cyc_etale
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
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC GlobalTheory.EtC.PrimLoc
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.E.AugBijPf.Root := by
  intro q U hq
  rcases subsingleton_or_nontrivial Γ(U, ⊤) with hA | hA
  · exact ⟨U, 𝟙 U, inferInstance, fun u => ⟨u, rfl⟩, ⟨⟨0, hq, Subsingleton.elim _ _⟩⟩⟩
  have hq0 : NeZero q := ⟨by rintro rfl; simp at hq⟩
  let B := AdjoinRoot (cyclotomic q Γ(U, ⊤))
  let φ : CommRingCat.of Γ(U, ⊤) ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap _ B)
  have he : Etale (Spec.map φ) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (cyc_etale q hq))
  have hs : Surjective (Spec.map φ) :=
    ⟨adjoinRoot_surj _ (cyclotomic.monic q _)
      (by simp [natDegree_cyclotomic, Nat.totient_pos, Nat.pos_of_ne_zero hq0.out, hq0.out])⟩
  refine ⟨pullback U.toSpecΓ (Spec.map φ), pullback.fst _ _, inferInstance, ?_, ?_⟩
  · intro u
    exact (Surjective.surj (f := pullback.fst U.toSpecΓ (Spec.map φ))) u
  · exact ⟨Prim.map ((pullback.snd U.toSpecΓ (Spec.map φ)).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) (cyc_root q hq)⟩
end UpperTheory.Cb
