-- Prove2me | solution 1 for GlobalTheory.relIndex_mul_periodLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:57:23.700393+00:00
-- url     : https://prove2.me/submissions/abc82d24-28cc-455e-bcd7-b73c9cd6c5ef

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (L : PeriodPair) {α : ℂ} (h0 : α ≠ 0)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    (((AddSubgroup.map (AddMonoidHom.mulLeft α) L.lattice.toAddSubgroup).relIndex
      L.lattice.toAddSubgroup : ℕ) : ℝ) = ‖α‖ ^ 2 := by
  classical
  let f : L.lattice →ₗ[ℤ] L.lattice := (LinearMap.mulLeft ℤ α).restrict (fun l hl => hα l hl)
  have hf : ∀ x : L.lattice, (f x : ℂ) = α * x := fun x => rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    have := congrArg (fun t : L.lattice => (t : ℂ)) hxy
    simp only [hf] at this
    exact Subtype.ext (mul_left_cancel₀ h0 this)
  have hsub : (AddSubgroup.map (AddMonoidHom.mulLeft α) L.lattice.toAddSubgroup).addSubgroupOf
      L.lattice.toAddSubgroup = (LinearMap.range f).toAddSubgroup := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, y.2, congrArg Subtype.val hy⟩
  have hidx := AddSubgroup.index_eq_natAbs_det L.latticeBasis (LinearMap.range f).toAddSubgroup
    (L.latticeBasis.map (LinearEquiv.ofInjective f hinj))
  have hdet : (L.latticeBasis.det fun i =>
      ((L.latticeBasis.map (LinearEquiv.ofInjective f hinj)) i : L.lattice)) =
      L.latticeBasis.repr (f (L.latticeBasis 0)) 0 * L.latticeBasis.repr (f (L.latticeBasis 1)) 1 -
      L.latticeBasis.repr (f (L.latticeBasis 1)) 0 * L.latticeBasis.repr (f (L.latticeBasis 0)) 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    rfl
  have hrep : ∀ x : L.lattice, α * x = (L.latticeBasis.repr (f x) 0 : ℤ) * L.ω₁ +
      (L.latticeBasis.repr (f x) 1 : ℤ) * L.ω₂ := by
    intro x
    have := congrArg (fun t : L.lattice => (t : ℂ)) (L.latticeBasis.sum_repr (f x))
    simp only [Fin.sum_univ_two, hf] at this
    rw [← this]
    simp
  have h1 := hrep (L.latticeBasis 0)
  have h2 := hrep (L.latticeBasis 1)
  rw [AddSubgroup.relIndex, hsub]
  refine (congrArg Nat.cast (hidx.trans (congrArg Int.natAbs hdet))).trans ?_
  generalize L.latticeBasis.repr (f (L.latticeBasis 0)) 0 = a at h1 h2 ⊢
  generalize L.latticeBasis.repr (f (L.latticeBasis 0)) 1 = c at h1 h2 ⊢
  generalize L.latticeBasis.repr (f (L.latticeBasis 1)) 0 = b at h1 h2 ⊢
  generalize L.latticeBasis.repr (f (L.latticeBasis 1)) 1 = d at h1 h2 ⊢
  simp only [PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one] at h1 h2
  have hD : L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im ≠ 0 := by
    intro hD
    have hind := LinearIndependent.pair_iff.mp L.indep
    have e1 := hind L.ω₂.im (-L.ω₁.im) (by
      apply Complex.ext <;> simp <;> linarith)
    have e2 := hind L.ω₂.re (-L.ω₁.re) (by
      apply Complex.ext <;> simp <;> linarith)
    have e3 : L.ω₂ = 0 := Complex.ext e2.1 e1.1
    have := hind 0 1 (by simp [e3])
    exact one_ne_zero this.2
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  have i2 := congrArg Complex.im h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero] at r1 i1 r2 i2
  have key : ((a * d - b * c : ℤ) : ℝ) = ‖α‖ ^ 2 := by
    apply mul_right_cancel₀ hD
    rw [Complex.sq_norm, Complex.normSq_apply]
    push_cast
    have : (α.re * L.ω₁.re - α.im * L.ω₁.im) * (α.re * L.ω₂.im + α.im * L.ω₂.re) -
        (α.re * L.ω₂.re - α.im * L.ω₂.im) * (α.re * L.ω₁.im + α.im * L.ω₁.re) =
        (a * L.ω₁.re + c * L.ω₂.re) * (b * L.ω₁.im + d * L.ω₂.im) -
        (b * L.ω₁.re + d * L.ω₂.re) * (a * L.ω₁.im + c * L.ω₂.im) := by
      rw [r1, i1, r2, i2]
    linear_combination -this
  rw [Nat.cast_natAbs, Int.cast_abs, key]
  exact abs_of_nonneg (by positivity)
end GlobalTheory
