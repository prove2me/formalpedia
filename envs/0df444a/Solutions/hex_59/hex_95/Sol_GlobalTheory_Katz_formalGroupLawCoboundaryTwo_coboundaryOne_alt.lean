-- Prove2me | solution 1 for GlobalTheory.Katz.formalGroupLawCoboundaryTwo_coboundaryOne_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:35:47.381254+00:00
-- url     : https://prove2.me/submissions/14d87216-7d15-498d-ba1e-58dadf1c7788

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Theorems.hex_72.hex_ab.Thm_GlobalTheory_Katz_CobCob_elim_has
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_Katz_CobCob_op_const
import Theorems.hex_48.hex_23.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsFirstVariables
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsSecondVariables
import Theorems.hex_93.hex_b9.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsThirdVariables
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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


section
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
namespace GlobalTheory
namespace Katz
namespace CobCob
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
end CobCob
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem at2_sub_of_hasSubst {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) (c c' : MvPowerSeries (Fin d ⊕ Fin d) R) :
    _root_.GlobalTheory.Katz.at2 (c - c') u v =
      _root_.GlobalTheory.Katz.at2 c u v - _root_.GlobalTheory.Katz.at2 c' u v := by
  unfold _root_.GlobalTheory.Katz.at2
  exact subst_sub h c c'
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem at2_subst_of_hasSubst {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) {a : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries (Fin d) R) :
    _root_.GlobalTheory.Katz.at2 (subst a f) u v =
      subst (fun i => _root_.GlobalTheory.Katz.at2 (a i) u v) f := by
  unfold _root_.GlobalTheory.Katz.at2
  exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) h f
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem at2_X_of_hasSubst {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) (s : Fin d ⊕ Fin d) :
    _root_.GlobalTheory.Katz.at2 (X s) u v = Sum.elim u v s := by
  unfold _root_.GlobalTheory.Katz.at2
  exact subst_X h s
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem at2_cob1_eq_subst_op_sub {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (f : MvPowerSeries (Fin d) R) :
    _root_.GlobalTheory.Katz.at2 (_root_.GlobalTheory.Katz.cob1 μ f) u v =
      subst (_root_.GlobalTheory.Katz.op μ u v) f - subst u f - subst v f := by
  unfold _root_.GlobalTheory.Katz.cob1 _root_.GlobalTheory.Katz.inL _root_.GlobalTheory.Katz.inR
  rw [at2_sub_of_hasSubst h, at2_sub_of_hasSubst h,
    at2_subst_of_hasSubst h hμ,
    at2_subst_of_hasSubst h (fun i => constantCoeff_X _),
    at2_subst_of_hasSubst h (fun i => constantCoeff_X _)]
  simp only [at2_X_of_hasSubst h, Sum.elim_inl, Sum.elim_inr]
  rfl
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem at2_add_of_hasSubst {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) (c c' : MvPowerSeries (Fin d ⊕ Fin d) R) :
    _root_.GlobalTheory.Katz.at2 (c + c') u v =
      _root_.GlobalTheory.Katz.at2 c u v + _root_.GlobalTheory.Katz.at2 c' u v := by
  unfold _root_.GlobalTheory.Katz.at2
  exact subst_add h c c'
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem at2_smul_of_hasSubst {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) (r : R) (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    _root_.GlobalTheory.Katz.at2 (r • c) u v = r • _root_.GlobalTheory.Katz.at2 c u v := by
  unfold _root_.GlobalTheory.Katz.at2
  exact subst_smul h r c
set_option autoImplicit false in
open CategoryTheory TensorProduct MvPowerSeries in
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type} in
private theorem op_addLaw_eq_add_of_hasSubst {u v : Fin d → MvPowerSeries τ R}
    (h : HasSubst (Sum.elim u v)) :
    _root_.GlobalTheory.Katz.op (_root_.GlobalTheory.Katz.addLaw R d) u v = fun i => u i + v i := by
  funext i
  unfold _root_.GlobalTheory.Katz.op _root_.GlobalTheory.Katz.addLaw
  rw [at2_add_of_hasSubst h, at2_X_of_hasSubst h,
    at2_X_of_hasSubst h]
  rfl
end Katz
end GlobalTheory
end

set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
open GlobalTheory.Katz
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries
namespace GlobalTheory.Katz
namespace _root_.GlobalTheory.Katz
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ)
    (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) →
    ∀ f : MvPowerSeries (Fin d) R,
    _root_.GlobalTheory.Katz.cob2 μ (_root_.GlobalTheory.Katz.cob1 μ f) =
      subst (_root_.GlobalTheory.Katz.op μ _root_.GlobalTheory.Katz.x1
        (_root_.GlobalTheory.Katz.op μ _root_.GlobalTheory.Katz.x2 _root_.GlobalTheory.Katz.x3)) f -
      subst (_root_.GlobalTheory.Katz.op μ
        (_root_.GlobalTheory.Katz.op μ _root_.GlobalTheory.Katz.x1 _root_.GlobalTheory.Katz.x2)
        _root_.GlobalTheory.Katz.x3) f ∧
    _root_.GlobalTheory.Katz.swap (_root_.GlobalTheory.Katz.cob1 μ f) -
      _root_.GlobalTheory.Katz.cob1 μ f =
      subst (fun i => _root_.GlobalTheory.Katz.swap (μ i)) f - subst μ f ∧
    (∀ c c', _root_.GlobalTheory.Katz.cob2 μ (c + c') =
      _root_.GlobalTheory.Katz.cob2 μ c + _root_.GlobalTheory.Katz.cob2 μ c' ∧
      _root_.GlobalTheory.Katz.cob2 μ (c - c') =
      _root_.GlobalTheory.Katz.cob2 μ c - _root_.GlobalTheory.Katz.cob2 μ c' ∧
      _root_.GlobalTheory.Katz.swap (c - c') =
      _root_.GlobalTheory.Katz.swap c - _root_.GlobalTheory.Katz.swap c') ∧
    (∀ (r : R) c, _root_.GlobalTheory.Katz.cob2 μ (r • c) = r • _root_.GlobalTheory.Katz.cob2 μ c ∧
      _root_.GlobalTheory.Katz.swap (r • c) = r • _root_.GlobalTheory.Katz.swap c) ∧
    _root_.GlobalTheory.Katz.IsLaw (_root_.GlobalTheory.Katz.addLaw R d) ∧
    (_root_.GlobalTheory.Katz.IsLaw μ →
      _root_.GlobalTheory.Katz.IsCoc μ (_root_.GlobalTheory.Katz.cob1 μ f)) := by
  intro R _ d μ hμ f
  have h1 := _root_.GlobalTheory.Katz.CobCob.constantCoeff_threeGroupsFirstVariables (R := R) (d := d)
  have h2 := _root_.GlobalTheory.Katz.CobCob.constantCoeff_threeGroupsSecondVariables (R := R) (d := d)
  have h3 := _root_.GlobalTheory.Katz.CobCob.constantCoeff_threeGroupsThirdVariables (R := R) (d := d)
  have h23 := _root_.GlobalTheory.Katz.CobCob.elim_has h2 h3
  have h12 := _root_.GlobalTheory.Katz.CobCob.elim_has h1 h2
  have h12_3 := _root_.GlobalTheory.Katz.CobCob.elim_has (_root_.GlobalTheory.Katz.CobCob.op_const hμ h1 h2) h3
  have h1_23 := _root_.GlobalTheory.Katz.CobCob.elim_has h1 (_root_.GlobalTheory.Katz.CobCob.op_const hμ h2 h3)
  have hs : HasSubst (Sum.elim (fun i : Fin d => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (fun i => X (Sum.inl i))) :=
    _root_.GlobalTheory.Katz.CobCob.elim_has (fun i => constantCoeff_X _) (fun i => constantCoeff_X _)
  have part1 : _root_.GlobalTheory.Katz.cob2 μ (_root_.GlobalTheory.Katz.cob1 μ f) =
      subst (_root_.GlobalTheory.Katz.op μ _root_.GlobalTheory.Katz.x1
        (_root_.GlobalTheory.Katz.op μ _root_.GlobalTheory.Katz.x2 _root_.GlobalTheory.Katz.x3)) f -
      subst (_root_.GlobalTheory.Katz.op μ
        (_root_.GlobalTheory.Katz.op μ _root_.GlobalTheory.Katz.x1 _root_.GlobalTheory.Katz.x2)
        _root_.GlobalTheory.Katz.x3) f := by
    unfold _root_.GlobalTheory.Katz.cob2
    rw [at2_cob1_eq_subst_op_sub h23 hμ, at2_cob1_eq_subst_op_sub h12_3 hμ,
      at2_cob1_eq_subst_op_sub h1_23 hμ, at2_cob1_eq_subst_op_sub h12 hμ]
    abel
  have part2 : _root_.GlobalTheory.Katz.swap (_root_.GlobalTheory.Katz.cob1 μ f) -
      _root_.GlobalTheory.Katz.cob1 μ f =
      subst (fun i => _root_.GlobalTheory.Katz.swap (μ i)) f - subst μ f := by
    have e : _root_.GlobalTheory.Katz.swap (_root_.GlobalTheory.Katz.cob1 μ f) =
        subst (fun i => _root_.GlobalTheory.Katz.swap (μ i)) f -
          _root_.GlobalTheory.Katz.inR f - _root_.GlobalTheory.Katz.inL f :=
      at2_cob1_eq_subst_op_sub hs hμ f
    rw [e]
    unfold _root_.GlobalTheory.Katz.cob1
    abel
  refine ⟨part1, part2, fun c c' => ⟨?_, ?_, ?_⟩, fun r c => ⟨?_, ?_⟩, ?_, fun hl => ?_⟩
  · unfold _root_.GlobalTheory.Katz.cob2
    rw [at2_add_of_hasSubst h23, at2_add_of_hasSubst h12_3,
      at2_add_of_hasSubst h1_23, at2_add_of_hasSubst h12]
    abel
  · unfold _root_.GlobalTheory.Katz.cob2
    rw [at2_sub_of_hasSubst h23, at2_sub_of_hasSubst h12_3,
      at2_sub_of_hasSubst h1_23, at2_sub_of_hasSubst h12]
    abel
  · unfold _root_.GlobalTheory.Katz.swap
    exact at2_sub_of_hasSubst hs c c'
  · unfold _root_.GlobalTheory.Katz.cob2
    rw [at2_smul_of_hasSubst h23, at2_smul_of_hasSubst h12_3,
      at2_smul_of_hasSubst h1_23, at2_smul_of_hasSubst h12]
    simp only [smul_sub, smul_add]
  · unfold _root_.GlobalTheory.Katz.swap
    exact at2_smul_of_hasSubst hs r c
  · have hc : ∀ i, constantCoeff (_root_.GlobalTheory.Katz.addLaw R d i) = 0 := by
      intro i
      simp [_root_.GlobalTheory.Katz.addLaw]
    refine ⟨hc, ?_, ?_, ?_⟩
    · rw [op_addLaw_eq_add_of_hasSubst
        (_root_.GlobalTheory.Katz.CobCob.elim_has (fun i => constantCoeff_X i) (fun _ => by simp))]
      funext i
      simp
    · intro i
      unfold _root_.GlobalTheory.Katz.swap _root_.GlobalTheory.Katz.addLaw
      rw [at2_add_of_hasSubst hs, at2_X_of_hasSubst hs,
        at2_X_of_hasSubst hs]
      simp [add_comm]
    · rw [op_addLaw_eq_add_of_hasSubst
          (_root_.GlobalTheory.Katz.CobCob.elim_has (_root_.GlobalTheory.Katz.CobCob.op_const hc h1 h2) h3),
        op_addLaw_eq_add_of_hasSubst h12,
        op_addLaw_eq_add_of_hasSubst
          (_root_.GlobalTheory.Katz.CobCob.elim_has h1 (_root_.GlobalTheory.Katz.CobCob.op_const hc h2 h3)),
        op_addLaw_eq_add_of_hasSubst h23]
      funext i
      exact add_assoc _ _ _
  · unfold _root_.GlobalTheory.Katz.IsCoc
    constructor
    · rw [part1, hl.assoc, sub_self]
    · rw [← sub_eq_zero, part2]
      simp [hl.comm]
end _root_.GlobalTheory.Katz
end GlobalTheory.Katz
