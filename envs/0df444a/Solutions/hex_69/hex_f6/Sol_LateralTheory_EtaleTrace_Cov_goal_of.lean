-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:00.720196+00:00
-- url     : https://prove2.me/submissions/17043dde-ad22-40ff-b1c9-1ca9f13a5efa

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Theorems.hex_ae.hex_7f.Thm_LateralTheory_EtaleTrace_Cov_kHom_mem_loc
import Theorems.hex_5a.hex_a5.Thm_LateralTheory_EtaleTrace_Cov_loc_local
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
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h1 : PNBasic) (h2 : GenIn) (h3 : GenOut) (h4 : GenUse) (h5 : JetSpan) (h6 : TrdegLe) (h7 : Project)
    (h8 : JetIndep) (h9 : JetUnram) (h10 : FieldDim) (h11 : FinSurj) (h12 : Fibre) : LCover := by
  intro k _ _ d X p hsp ⟨N, ι, hι, hιp⟩ hX
  let _ : Algebra k X.functionField := (kHom p).toAlgebra
  obtain ⟨v, i₀, hv1, hv⟩ := h2 k p N ι hιp
  have cv := h4 k p N ι v hv
  have hgen : ∀ z : X.functionField, ∃ f g : MvPolynomial (Fin (N + 1)) k, z = aeval v g / aeval v f := by
    intro z
    obtain ⟨n, f, g, -, -, -, h⟩ := (cv.range z).1 (ι.stalkMap_surjective (genericPoint X) z)
    exact ⟨f, g, h⟩
  obtain ⟨hspan, hess⟩ := h5 k X.functionField _ v i₀ hv1 hgen
  have hd := h10 k d p hsp.2
  have htr := h6 k X.functionField
  rw [hd] at htr
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := h7 k X.functionField d hd htr _ v hspan
  have hfree : ∀ x : X, ∃ i, v i ≠ 0 ∧ ∀ j, v j / v i ∈ loc X x := by
    intro x
    have htop : ⨆ i, Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) = ⊤ := by
      apply Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, isHomogeneous_X k i⟩)
      rw [eq_top_iff]
      rintro f -
      induction f using MvPolynomial.induction_on with
      | C a => exact Subalgebra.algebraMap_mem _ (⟨C a, isHomogeneous_C _ a⟩ : homogeneousSubmodule (Fin (N + 1)) k 0)
      | add f g hf hg => exact add_mem hf hg
      | mul_X f i hf => exact mul_mem hf (Algebra.subset_adjoin ⟨i, rfl⟩)
    have hx : ι x ∈ ⨆ i, Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) := by
      rw [htop]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    obtain ⟨a, b⟩ := (cv.opens 1 one_pos _ (isHomogeneous_X k i) x).1 hi
    exact ⟨i, by simpa using a, fun j => by simpa using b _ (isHomogeneous_X k j)⟩
  have hwx : ∀ x : X, ∃ i, w i ≠ 0 ∧ ∀ j, v j / w i ∈ loc X x := fun x =>
    hw4 _ (loc_local X x) (kHom_mem_loc p x) (hfree x)
  have hc : ∀ i, ∃ c : Fin (N + 1) → k, w i = ∑ j, kHom p (c j) * v j := by
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hw1 i)
    exact ⟨c, by rw [← hc]; exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _⟩
  have hww : ∀ x : X, ∃ i, w i ≠ 0 ∧ ∀ j, w j / w i ∈ loc X x := by
    intro x
    obtain ⟨i, hi, h⟩ := hwx x
    refine ⟨i, hi, fun j => ?_⟩
    obtain ⟨c, hc⟩ := hc j
    rw [hc, Finset.sum_div]
    exact sum_mem fun l _ => by rw [mul_div_assoc]; exact mul_mem (kHom_mem_loc p x _) (h l)
  obtain ⟨π, hπ, hg⟩ := h3 k p d w hww
  have cw := h4 k p d π w hg
  obtain ⟨hfin, hsurj⟩ := h11 k p hsp.1 N d ι π v w hι hπ cv cw hc hwx (h8 k X.functionField _ w hw3)
  obtain ⟨hint, -, hft⟩ := h1 k d
  obtain ⟨i, hi, -⟩ := hwx (genericPoint X)
  have hun := h9 k X.functionField _ (π.stalkMap (genericPoint X)).hom _ w i hi hw2
    (fun c => (cw.range _).2 ⟨0, 1, C c, isHomogeneous_one _ _, isHomogeneous_C _ c, by simp, by simp; rfl⟩)
    (fun j => (cw.range _).2 ⟨1, MvPolynomial.X i, MvPolynomial.X j, isHomogeneous_X k i, isHomogeneous_X k j,
      by simpa using hi, by simp⟩)
  obtain ⟨t, ht⟩ := h12 k p (PNto k d) π hπ hft hfin hsurj hun
  exact ⟨π, t, hπ, hfin, hsurj, ht⟩
end LateralTheory.EtaleTrace.Cov
