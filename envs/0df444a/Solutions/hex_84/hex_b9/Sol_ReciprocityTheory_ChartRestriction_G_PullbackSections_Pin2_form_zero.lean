-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2.form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:46.512339+00:00
-- url     : https://prove2.me/submissions/c97c76f5-bfd8-4a18-8489-d77918460cbd

import Definitions.hex_91.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin1
import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
import Theorems.hex_fa.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_star_real_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.I2
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2
theorem _root_.solution {g : ℕ} (D : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (S : Set (Fin g → ℂ))
    (hS : Submodule.span ℝ S = ⊤)
    (addL : ∀ z z' w, D (z + z') w = D z w + D z' w) (smulL : ∀ (t : ℂ) z w, D (t • z) w = t * D z w)
    (addR : ∀ z w w', D z (w + w') = D z w + D z w') (smulR : ∀ (t : ℝ) z w, D z ((t : ℂ) • w) = t * D z w)
    (h0 : ∀ p ∈ S, ∀ q ∈ S, (D (star p) (star q)).im = 0) (z w : Fin g → ℂ) : D z w = 0 := by
  have hrs : ∀ (t : ℝ) (u : Fin g → ℂ), t • u = (t : ℂ) • u := fun t u => by
    ext i
    simp [Complex.real_smul]
  have hstar_smul : ∀ (t : ℝ) (u : Fin g → ℂ), star (t • u) = t • star u := fun t u => by
    rw [hrs, hrs, star_real_smul]
  have hD0 : ∀ u, D 0 u = 0 := fun u => by simpa using smulL 0 0 u
  have hD0' : ∀ u, D u 0 = 0 := fun u => by simpa using smulR 0 u 0

  let N1 : Submodule ℝ (Fin g → ℂ) :=
    { carrier := {u | ∀ q ∈ S, (D (star u) (star q)).im = 0}
      add_mem' := by
        intro a b ha hb q hq
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [star_add, addL, Complex.add_im, ha q hq, hb q hq, add_zero]
      zero_mem' := by
        intro q _
        rw [star_zero, hD0, Complex.zero_im]
      smul_mem' := by
        intro t a ha q hq
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [hstar_smul, hrs, smulL, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ha q hq, mul_zero,
          zero_mul, add_zero] }
  have hN1 : ∀ u, u ∈ N1 := by
    intro u
    have h : (⊤ : Submodule ℝ (Fin g → ℂ)) ≤ N1 := by
      rw [← hS]
      refine Submodule.span_le.2 ?_
      intro p hp
      show ∀ q ∈ S, _
      exact h0 p hp
    exact h Submodule.mem_top
  have h1 : ∀ u, ∀ q ∈ S, (D u (star q)).im = 0 := by
    intro u
    have hm : ∀ q ∈ S, (D (star (star u)) (star q)).im = 0 := hN1 (star u)
    rw [star_star] at hm
    exact hm

  let N2 : Submodule ℝ (Fin g → ℂ) :=
    { carrier := {q | ∀ u, (D u (star q)).im = 0}
      add_mem' := by
        intro a b ha hb u
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [star_add, addR, Complex.add_im, ha u, hb u, add_zero]
      zero_mem' := by
        intro u
        rw [star_zero, hD0', Complex.zero_im]
      smul_mem' := by
        intro t a ha u
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [hstar_smul, hrs, smulR, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ha u, mul_zero,
          zero_mul, add_zero] }
  have hN2 : ∀ q, q ∈ N2 := by
    intro q
    have h : (⊤ : Submodule ℝ (Fin g → ℂ)) ≤ N2 := by
      rw [← hS]
      refine Submodule.span_le.2 ?_
      intro p hp
      show ∀ u, _
      exact fun u => h1 u p hp
    exact h Submodule.mem_top
  have h2 : ∀ u q, (D u q).im = 0 := by
    intro u q
    have hm : ∀ u, (D u (star (star q))).im = 0 := hN2 (star q)
    rw [star_star] at hm
    exact hm u
  have hre : (D z w).re = 0 := by
    have h := h2 (Complex.I • z) w
    rw [smulL, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h
    exact h
  exact Complex.ext_iff.2 ⟨by simp [hre], by simp [h2 z w]⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2
