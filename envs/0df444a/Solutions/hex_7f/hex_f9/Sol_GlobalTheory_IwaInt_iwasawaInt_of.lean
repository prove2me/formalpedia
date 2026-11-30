-- Prove2me | solution 1 for GlobalTheory.IwaInt.iwasawaInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:46:59.150385+00:00
-- url     : https://prove2.me/submissions/b7cf2fe3-97c0-4cf5-915c-bb7fcba1f788

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Theorems.hex_d0.hex_57.Thm_GlobalTheory_IwaInt_lintegral_equivariant_left_invariant
import Theorems.hex_75.hex_d3.Thm_GlobalTheory_IwaInt_haarGC
import Theorems.hex_57.hex_18.Thm_GlobalTheory_IwaInt_haarBC
import Theorems.hex_3f.hex_97.Thm_GlobalTheory_IwaInt_exists_kappa_beta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}
namespace GlobalTheory.IwaInt
theorem _root_.solution (hI : IwasawaKC) : IwasawaInt := by
  intro n ε y κ₁ β₁ hy h F hF
  obtain ⟨κ, β, hκ, hβ, hdec, huniq⟩ := exists_kappa_beta hI ε
  obtain ⟨lam, l1, l2, l3, l4⟩ := haarGC ε
  obtain ⟨μ, m1, m2, m3, m4⟩ := haarBC ε
  have hu : ∀ (k : KG ε) (b : BC ε), κ (iK ε k * jB ε b) = k ∧ β (iK ε k * jB ε b) = b := fun k b => by
    obtain ⟨e1, e2⟩ := huniq (iK ε k * jB ε b) (toMK k) b.1.1 k.2 ⟨b.1.isUnit, b.2.1⟩ b.2.2.1 b.2.2.2 rfl
    exact ⟨Subtype.ext (Subtype.ext (Units.ext e1)), Subtype.ext (Units.ext e2)⟩
  have hr : ∀ x b, κ (x * jB ε b) = κ x ∧ β (x * jB ε b) = β x * b := fun x b => by
    have := hu (κ x) (β x * b)
    rwa [map_mul, ← mul_assoc, ← hdec x] at this
  have hl : ∀ k x, β (iK ε k * x) = β x := fun k x => by
    have := (hu (k * κ x) (β x)).2
    rwa [map_mul, mul_assoc, ← hdec x] at this
  have h1 : ∀ k, κ (iK ε k) = k ∧ β (iK ε k) = 1 := fun k => by
    have := hu k 1
    rwa [map_one, mul_one] at this
  have hvalB : Continuous (fun g : BC ε => g.1.1) := Units.continuous_val.comp continuous_subtype_val
  have hpos : ∀ (b : BC ε) l, 0 < ‖b.1.1 l l‖ := fun b l => norm_pos_iff.2 (b.2.2.2 l).ne'
  set d : BC ε → ℝ := fun b => ∏ l, ‖b.1.1 l l‖ ^ (4 * rhoC ε l) with hd
  have dpos : ∀ b, 0 < d b := fun b => Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (hpos _ _) _
  have dcont : Continuous d := continuous_finset_prod _ fun l _ =>
    (hvalB.matrix_elem l l).norm.rpow_const fun b => Or.inl (hpos b l).ne'
  have dmul : ∀ a b, d (a * b) = d a * d b := fun a b => by
    simp only [hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul, ← isLo_mul_diag a.2.2.1 b.2.2.1]
    rfl
  have done : d 1 = 1 := by simp [hd]
  have hi : Continuous (iK ε) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hj : Continuous (jB ε) := continuous_subtype_val.subtype_mk _
  have Dm : Measurable fun b => ENNReal.ofReal (d b) := dcont.measurable.ennreal_ofReal
  have key := lintegral_equivariant_left_invariant (GC ε) (KG ε) (BC ε) (iK ε) (jB ε) β (muK ε) lam μ (fun b => ENNReal.ofReal (d b))
    hi.measurable hj.measurable hβ.measurable (fun x => ⟨_, hdec x⟩) (fun x b => (hr x b).2) hl
    inferInstance inferInstance l1 l2 l3 (fun b => l4 (jB ε b) b.2) m1 m2 m3 Dm
    (fun b => ⟨(ENNReal.ofReal_pos.2 (dpos b)).ne', ENNReal.ofReal_ne_top⟩)
    (fun a b => by rw [dmul, ENNReal.ofReal_mul (dpos a).le]) m4
  let Y : GC ε := ⟨hy.1.unit, hy.2⟩
  have hYc : Continuous fun k => Y * iK ε k := continuous_const.mul hi
  have hm : Measurable fun k => κ (Y * iK ε k) := (hκ.comp hYc).measurable
  have hm2 : Measurable fun k => ENNReal.ofReal (d (β (Y * iK ε k))) := Dm.comp (hβ.comp hYc).measurable
  have hmap : Measure.map (fun k => κ (Y * iK ε k))
      ((muK ε).withDensity fun k => ENNReal.ofReal (d (β (Y * iK ε k)))) = muK ε := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hm, lintegral_withDensity_eq_lintegral_mul _ hm2 (g := fun k => f (κ (Y * iK ε k))) (hf.comp hm)]
    have := key (fun x => ENNReal.ofReal (d (β x)) * f (κ x))
      ((Dm.comp hβ.measurable).mul (hf.comp hκ.measurable))
      (fun x b => by
        rw [(hr x b).1, (hr x b).2, dmul, ENNReal.ofReal_mul (dpos _).le]; ring) Y
    simpa [h1, done] using this
  have hFc : Continuous fun k : KG ε => F (toMK k) :=
    hF.comp_continuous (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
      fun k => k.2
  conv_rhs => rw [← hmap]
  rw [integral_map hm.aemeasurable hFc.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm2 (by simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h k
  obtain ⟨e1, e2⟩ := huniq (Y * iK ε k) (κ₁ k) (β₁ k) a1 a2 a3 a4 a5
  simp only [ENNReal.toReal_ofReal (dpos _).le, e1, Complex.real_smul]
  rw [mul_comm]
  simp only [hd, e2]
end GlobalTheory.IwaInt
