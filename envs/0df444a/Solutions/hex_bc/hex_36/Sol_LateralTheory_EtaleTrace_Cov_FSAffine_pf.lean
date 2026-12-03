-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.FSAffine_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:00:39.268987+00:00
-- url     : https://prove2.me/submissions/97c09f26-7beb-4850-a756-3e90232915f8

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
import Theorems.hex_c8.hex_78.Thm_LateralTheory_EtaleTrace_Cov_eval_linear_form_div_mem_local_ring_of_coordinates_div_mem
import Theorems.hex_a6.hex_ea.Thm_LateralTheory_EtaleTrace_Cov_linForm
import Theorems.hex_9d.hex_b8.Thm_LateralTheory_EtaleTrace_Cov_PN_cover__9db866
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
theorem _root_.solution : FSAffine := by
  intro k _ X _ p N d ι π v w hι cv cw hlin hx
  have : IsAffineHom ι := inferInstance
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  obtain ⟨i, hi⟩ := PN_cover k d y
  obtain ⟨L, hL, evL⟩ := linForm (kHom p) v (w i) (hlin i)
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) k).IsHomogeneous 1 := isHomogeneous_X _ _
  have heq : π ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (d + 1)) k) (MvPolynomial.X i) =
      ι ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) L := by
    ext x
    change x ∈ π ⁻¹ᵁ _ ↔ x ∈ ι ⁻¹ᵁ _
    rw [cw.opens 1 one_pos _ hXi x, cv.opens 1 one_pos L hL x, eval₂_X, evL]
    constructor
    · rintro ⟨hne, H⟩
      refine ⟨hne, fun g hg => eval_linear_form_div_mem_local_ring_of_coordinates_div_mem p x v (w i) (fun j => ?_) g hg⟩
      obtain ⟨i', hi', hv'⟩ := hx x
      have h1 : w i' / w i ∈ loc X x := by simpa using H (MvPolynomial.X i') (isHomogeneous_X _ _)
      have : v j / w i = v j / w i' * (w i' / w i) := by field_simp
      rw [this]; exact (loc X x).mul_mem (hv' j) h1
    · rintro ⟨hne, H⟩
      refine ⟨hne, fun g hg => eval_linear_form_div_mem_local_ring_of_coordinates_div_mem p x w (w i) (fun l => ?_) g hg⟩
      obtain ⟨L', hL', evL'⟩ := linForm (kHom p) v (w l) (hlin l)
      rw [← evL']; exact H L' hL'
  refine ⟨_, hi, Proj.isAffineOpen_basicOpen _ _ ((mem_homogeneousSubmodule 1 _).mpr hXi) one_pos, ?_⟩
  rw [heq]
  exact (Proj.isAffineOpen_basicOpen _ _ ((mem_homogeneousSubmodule 1 _).mpr hL) one_pos).preimage ι
end LateralTheory.EtaleTrace.Cov
