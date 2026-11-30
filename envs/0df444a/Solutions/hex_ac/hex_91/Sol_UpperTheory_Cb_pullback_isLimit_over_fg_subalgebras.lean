-- Prove2me | solution 1 for UpperTheory.Cb.pullback_isLimit_over_fg_subalgebras
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:49.199523+00:00
-- url     : https://prove2.me/submissions/2149b583-241d-4b33-b1de-f329bc122366

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_45.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PullbackIsLimitOverFgSubalgebras
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_7f.hex_9a.Thm_LateralTheory_E_LeafObjGluePf_fp_snd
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


section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
  LateralTheory.E.LeafInclPiecePf
namespace UpperTheory.Cb.PiLocalization₂
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω)
variable {R} in
private theorem lvl_isPullback {R1 R2 : Subalgebra k Ω} (h1 : R ≤ R1) (h : R ≤ R2) (h' : R1 ≤ R2)
    {D : Scheme.{0}} (q : D ⟶ Sp R) :
    IsPullback (lvl h1 h h' q) (pullback.snd q (incl h)) (pullback.snd q (incl h1)) (incl h') := by
  refine IsPullback.of_right (h₁₂ := pullback.fst q (incl h1)) (v₁₃ := q) (h₂₂ := incl h1) ?_
    (lvl_snd h1 h h' q) (IsPullback.of_hasPullback q (incl h1))
  rw [lvl_fst, incl_comp h1 h h']
  exact IsPullback.of_hasPullback q (incl h)
variable {D : Scheme.{0}} (q : D ⟶ Sp R)
variable {R q} in

private theorem factor (hR : R.FG) (hq : FP q) {Y Z : Scheme.{0}} {g : Y ⟶ Sp Ω} {v : Y ⟶ D}
    (hp : IsPullback v g q (toR R)) (qZ : Z ⟶ Sp R) (hZ : LocallyOfFinitePresentation qZ)
    (a : Y ⟶ Z) (ha : a ≫ qZ = v ≫ q) :
    ∃ (R1 : Subalgebra k Ω) (h1 : R ≤ R1), R1.FG ∧ ∃ u : pullback q (incl h1) ⟶ Z,
      bcLift h1 hp.w ≫ u = a ∧ u ≫ qZ = pullback.fst q (incl h1) ≫ q := by
  classical
  have : Nonempty (Lev R) := ⟨⟨R, le_rfl, hR⟩⟩
  have := lev_directed R
  have : IsFiltered (Lev R) := isFiltered_of_directed_le_nonempty _
  have i1 : ∀ {s t : (Lev R)ᵒᵖ} (h : s ⟶ t), IsAffineHom ((stages R q).map h) := fun {s t} h ↦
    MorphismProperty.of_isPullback
      (lvl_isPullback t.unop.2.1 s.unop.2.1 (leOfHom h.unop : t.unop.1 ≤ s.unop.1) q).flip inferInstance
  have i2 : ∀ s : (Lev R)ᵒᵖ, CompactSpace ((stages R q).obj s) := fun s ↦ by
    have h : QuasiCompact (pullback.snd q (incl s.unop.2.1)) := (fp_snd q (incl s.unop.2.1) hq).2.1
    change CompactSpace ↥(pullback q (incl s.unop.2.1))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd q (incl s.unop.2.1))
  have i3 : ∀ s : (Lev R)ᵒᵖ, QuasiSeparatedSpace ((stages R q).obj s) := fun s ↦
    (quasiSeparated_iff_quasiSeparatedSpace (pullback.snd q (incl s.unop.2.1))).mp
      (fp_snd q (incl s.unop.2.1) hq).2.2
  obtain ⟨s, u, h₁, h₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (stages R q) (stagesToConstantSpec R q) qZ (stagesCone hp.w) (stagesIsLimit hR hp) a (by
      refine NatTrans.ext (funext fun s ↦ ?_)
      change bcLift s.unop.2.1 hp.w ≫ pullback.fst q (incl s.unop.2.1) ≫ q = a ≫ qZ
      rw [ha]
      exact pullback.lift_fst_assoc _ _ _ _)
  exact ⟨s.unop.1, s.unop.2.1, s.unop.2.2, u, h₁, h₂⟩
end UpperTheory.Cb.PiLocalization₂
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
  LateralTheory.E.LeafInclPiecePf
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.E.LeafInclPiecePf.LeafInclMap := by
  intro k _ Ω _ _ X f hf U W hWU R hR DU DW qU qW vU vW hqU hqW hU hW
  obtain ⟨R1, h1, hR1, u, hu, hu'⟩ := UpperTheory.Cb.PiLocalization₂.factor hR hqW hW qU hqU.1 (X.homOfLE hWU ≫ vU) (by
    rw [Category.assoc, hU.w, hW.w]
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc])
  refine ⟨R1, h1, hR1, pullback.lift u (pullback.snd qW (incl h1)) ?_, pullback.lift_snd _ _ _, ?_⟩
  · rw [hu', pullback.condition]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hu, Category.assoc]
      unfold bcLift
      rw [pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      unfold bcLift
      rw [pullback.lift_snd, pullback.lift_snd]
      simp only [Category.assoc, Scheme.homOfLE_ι_assoc]
end UpperTheory.Cb
