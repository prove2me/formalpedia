-- Prove2me | solution 1 for GlobalTheory.HWL.IoLayer.ext_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:30.398488+00:00
-- url     : https://prove2.me/submissions/d1ff8304-bc12-45c5-88a2-bbe1a0aa14e6

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_HWL_IoLayer_sep_of_haus
import Theorems.hex_83.hex_5b.Thm_GlobalTheory_HWL_IoLayer_lim_of_precomplete
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_a5.hex_e0.Thm_GlobalTheory_Decompl_Near_mono
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {O A E S : Type} [CommRing O] [CommRing A] [CommRing E] [CommRing S]
  [Algebra O A] [Algebra O E] [Algebra O S] [Algebra A E] [IsScalarTower O A E]
namespace GlobalTheory.HWL.IoLayer
theorem _root_.solution (p : ℕ) (π : A)
    (hd : ∀ (x : E) (k : ℕ), ∃ (a : A) (m : ℕ),
      x * algebraMap A E (π ^ m) - algebraMap A E a ∈ Ideal.span {((p : ℕ) : E) ^ k})
    (hsat : ∀ (a : A) (k : ℕ), algebraMap A E a ∈ Ideal.span {((p : ℕ) : E) ^ k} →
      ∃ b : A, a = ((p : ℕ) : A) ^ k * b)
    [IsAdicComplete (Ideal.span {(p : S)}) S] (f : A →ₐ[O] S) (hf : IsUnit (f π)) :
    ∃ F : E →ₐ[O] S, ∀ a, F (algebraMap A E a) = f a := by
  let Rel : ℕ → E → S → Prop := fun k x y => ∃ (a : A) (m : ℕ),
    (p : E) ^ k ∣ x * algebraMap A E π ^ m - algebraMap A E a ∧ (p : S) ^ k ∣ y * f π ^ m - f a
  have uniq : ∀ k x y y', Rel k x y → Rel k x y' → (p : S) ^ k ∣ y - y' := by
    rintro k x y y' ⟨a, m, ⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨a', m', ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    obtain ⟨b, hb⟩ := hsat (a * π ^ m' - a' * π ^ m) k (Ideal.mem_span_singleton.2
      ⟨c' * algebraMap A E π ^ m - c * algebraMap A E π ^ m', by
        simp only [map_sub, map_mul, map_pow]
        linear_combination algebraMap A E π ^ m * hc' - algebraMap A E π ^ m' * hc⟩)
    have h1 := congrArg f hb
    simp only [map_sub, map_mul, map_pow, map_natCast] at h1
    rw [← (hf.pow (m + m')).dvd_mul_right]
    exact ⟨d * f π ^ m' - d' * f π ^ m + f b, by
      linear_combination f π ^ m' * hd - f π ^ m * hd' + h1⟩
  have mono : ∀ j k x y, j ≤ k → Rel k x y → Rel j x y := by
    rintro j k x y hjk ⟨a, m, h1, h2⟩
    exact ⟨a, m, (pow_dvd_pow _ hjk).trans h1, (pow_dvd_pow _ hjk).trans h2⟩
  have ex1 : ∀ k x, ∃ y, Rel k x y := by
    intro k x
    obtain ⟨a, m, h⟩ := hd x k
    obtain ⟨u, hu⟩ := (hf.pow m).exists_left_inv
    refine ⟨f a * u, a, m, by simpa using Ideal.mem_span_singleton.1 h, ?_⟩
    rw [mul_assoc, hu]; simp
  have ex : ∀ x, ∃ y, ∀ k, Rel k x y := by
    intro x
    choose y hy using fun k => ex1 k x
    obtain ⟨L, hL⟩ := lim_of_precomplete (p : S) y fun m n hmn =>
      uniq m x _ _ (hy m) (mono _ _ _ _ hmn (hy n))
    refine ⟨L, fun k => ?_⟩
    obtain ⟨a, m, h1, h2⟩ := hy k
    refine ⟨a, m, h1, ?_⟩
    convert dvd_sub h2 ((hL k).mul_right (f π ^ m)) using 1
    ring
  choose F hF using ex
  have eqF : ∀ x y, (∀ k, Rel k x y) → F x = y := fun x y h => by
    rw [← sub_eq_zero]
    exact sep_of_haus (p : S) _ fun k => uniq k x _ _ (hF x k) (h k)
  have hA : ∀ a, F (algebraMap A E a) = f a := fun a => eqF _ _ fun k => ⟨a, 0, by simp, by simp⟩
  have hadd : ∀ x x', F (x + x') = F x + F x' := fun x x' => eqF _ _ fun k => by
    obtain ⟨a, m, h1, h2⟩ := hF x k
    obtain ⟨a', m', h1', h2'⟩ := hF x' k
    refine ⟨a * π ^ m' + a' * π ^ m, m + m', ?_, ?_⟩
    · convert dvd_add (h1.mul_right (algebraMap A E π ^ m')) (h1'.mul_right (algebraMap A E π ^ m)) using 1
      simp only [map_add, map_mul, map_pow]; ring
    · convert dvd_add (h2.mul_right (f π ^ m')) (h2'.mul_right (f π ^ m)) using 1
      simp only [map_add, map_mul, map_pow]; ring
  have hmul : ∀ x x', F (x * x') = F x * F x' := fun x x' => eqF _ _ fun k => by
    obtain ⟨a, m, h1, h2⟩ := hF x k
    obtain ⟨a', m', h1', h2'⟩ := hF x' k
    refine ⟨a * a', m + m', ?_, ?_⟩
    · convert dvd_add (h1.mul_right (x' * algebraMap A E π ^ m')) (h1'.mul_left (algebraMap A E a)) using 1
      simp only [map_mul]; ring
    · convert dvd_add (h2.mul_right (F x' * f π ^ m')) (h2'.mul_left (f a)) using 1
      simp only [map_mul]; ring
  refine ⟨{ toFun := F
            map_one' := by simpa using hA 1
            map_mul' := hmul
            map_zero' := by simpa using hA 0
            map_add' := hadd
            commutes' := fun r => ?_ }, hA⟩
  change F _ = _
  rw [IsScalarTower.algebraMap_apply O A E, hA, f.commutes]
end GlobalTheory.HWL.IoLayer
