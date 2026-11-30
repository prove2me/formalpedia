-- Prove2me | solution 1 for LateralTheory.E.LeafCov2Pf.LeafCov2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:37:25.130962+00:00
-- url     : https://prove2.me/submissions/1f7ac890-b76e-4e40-b5bd-a381b4f25a48

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_d4.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_EtLocOfOpens
import Theorems.hex_80.hex_22.Thm_LateralTheory_E_LeafCov2Pf_etLoc_of_opens
import Theorems.hex_b3.hex_72.Thm_LateralTheory_E_LeafCov2Pf_agree_at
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov2Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafCov2Pf
theorem _root_.solution : LeafCov2 := by
  intro B W _ _ α I hα hQ U hU T a b h
  have : Etale (Spec.map (CommRingCat.ofHom α)) := HasRingHomProperty.Spec_iff.2 hα
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom α)) := inferInstance
  let π := Spec.map (CommRingCat.ofHom α)
  let l : T ⟶ pullback π π := pullback.lift a b h
  let D := pullback.diagonal π
  let O1 : T.Opens := (a ≫ π) ⁻¹ᵁ U
  let O2 : T.Opens := l ⁻¹ᵁ D.opensRange
  have hP : ∀ {V V' : Scheme.{0}} (j : V' ⟶ V) (k : V ⟶ T),
      (k ≫ a = k ≫ b ∨ ∃ u : V ⟶ (U : Scheme.{0}), u ≫ U.ι = k ≫ a ≫ π) →
      ((j ≫ k) ≫ a = (j ≫ k) ≫ b ∨ ∃ u : V' ⟶ (U : Scheme.{0}), u ≫ U.ι = (j ≫ k) ≫ a ≫ π) := by
    rintro V V' j k (hk | ⟨u, hu⟩)
    · left; rw [Category.assoc, Category.assoc, hk]
    · right; exact ⟨j ≫ u, by rw [Category.assoc, hu, Category.assoc]⟩
  have hcov : TopologicalSpace.IsOpenCover (fun i : Bool => cond i O1 O2) := by
    refine eq_top_iff.2 fun t _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases ht : (a ≫ π) t ∈ U
    · exact ⟨true, ht⟩
    · refine ⟨false, ?_⟩
      have e := agree_at α I hQ U hU T a b h t ht
      obtain ⟨s⟩ : Nonempty (Spec (T.residueField t)) := ⟨IsLocalRing.closedPoint (T.residueField t)⟩
      have hl : T.fromSpecResidueField t ≫ l = (T.fromSpecResidueField t ≫ a) ≫ D := by
        apply pullback.hom_ext
        · simp only [l, D, Category.assoc]
          erw [pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
        · simp only [l, D, Category.assoc]
          erw [pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, e]
      show l t ∈ D.opensRange
      rw [← Scheme.fromSpecResidueField_apply t s, ← Scheme.Hom.comp_apply, hl]
      exact ⟨(T.fromSpecResidueField t ≫ a) s, rfl⟩
  refine etLoc_of_opens T _ hP _ hcov ?_
  rintro (_ | _)
  · left
    have hR : D.opensRange.ι = D.isoOpensRange.inv ≫ D := by
      rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
    have e := morphismRestrict_ι l D.opensRange
    have ea : O2.ι ≫ a = (l ∣_ D.opensRange) ≫ D.isoOpensRange.inv := by
      have := e =≫ pullback.fst π π
      simp only [Category.assoc, hR, D, l, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at this
      exact this.symm
    have eb : O2.ι ≫ b = (l ∣_ D.opensRange) ≫ D.isoOpensRange.inv := by
      have := e =≫ pullback.snd π π
      simp only [Category.assoc, hR, D, l, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at this
      exact this.symm
    exact ea.trans eb.symm
  · right
    exact ⟨(a ≫ π) ∣_ U, morphismRestrict_ι _ _⟩
end LateralTheory.E.LeafCov2Pf
