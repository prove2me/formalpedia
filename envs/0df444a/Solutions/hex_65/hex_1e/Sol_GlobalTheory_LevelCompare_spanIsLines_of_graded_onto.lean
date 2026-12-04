-- Prove2me | solution 1 for GlobalTheory.LevelCompare.spanIsLines_of_graded_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:25.223173+00:00
-- url     : https://prove2.me/submissions/aca172d8-b460-4a85-b316-07285f32db72

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_09.hex_a8.Thm_GlobalTheory_SenLines_Coords_lines_apply
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_SenLines_Coords_lines_sum
import Theorems.hex_94.hex_35.Thm_GlobalTheory_SenLines_Coords_serAct_lines
import Theorems.hex_b8.hex_c6.Thm_GlobalTheory_SenLines_SplitFil_exists_coef
import Theorems.hex_1d.hex_31.Thm_GlobalTheory_WachTie_Laur_co_tw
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.WachTie.Laur.co_tw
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
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {L M M' M'' : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
open GlobalTheory.SenLines.Coords
namespace GlobalTheory.LevelCompare
theorem _root_.solution {N : Type} (E : N → ℤ → M) {r : ℕ} (u : Fin r → ℤ) (d : Fin r → M)
    (hd : LinearIndependent L d) (A : ℤ → Submodule L M)
    (hA : ∀ a, A a = Submodule.span L (d '' {k | a ≤ u k})) (h1 : ∀ x k, E x k ∈ A (-k))
    (h2 : ∀ k, ∀ w ∈ A (-k), ∃ x : N, (∀ j < k, E x j ∈ A (-j + 1)) ∧ E x k - w ∈ A (-k + 1)) :
    SpanIsLines E u d L := by
  classical
  have hex : ∀ x (m : ℤ), ∃ c : Fin r → L, (∀ k, u k < -m → c k = 0) ∧ E x m = ∑ k, c k • d k := fun x m =>
    SplitFil.exists_coef u d (-m) _ (hA _ ▸ h1 x m)
  choose c hc hyc using hex
  let e : N → Fin r → L⟦X⟧ := fun x k => PowerSeries.mk fun j => c x ((j : ℤ) - u k) k
  have he : ∀ x, E x = lines u d (e x) := fun x => by
    funext m
    rw [lines_apply, hyc]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold zc
    split_ifs with h
    · rw [coeff_mk, Int.toNat_of_nonneg h, add_sub_cancel_right]
    · rw [hc x m k (by omega)]
  have hz : ∀ (a : ℤ) (v : Fin r → L), ∑ k, v k • d k ∈ A a → ∀ k, u k < a → v k = 0 := fun a v hv k hk => by
    obtain ⟨c', hc', h⟩ := SplitFil.exists_coef u d a _ (hA _ ▸ hv)
    have := Fintype.linearIndependent_iff.1 hd (fun k => v k - c' k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) k
    rw [sub_eq_zero.1 this, hc' k hk]
  choose x hx hx' using fun s => h2 (-u s) (d s) (by
    rw [hA]; exact Submodule.subset_span ⟨s, by simp, rfl⟩)
  let Mx : Matrix (Fin r) (Fin r) L⟦X⟧ := Matrix.of fun k s => e (x s) k
  have hM0 : ∀ k s, constantCoeff (Mx k s) = c (x s) (-u k) k := fun k s => by
    simp [Mx, e, ← coeff_zero_eq_constantCoeff_apply]
  have hlt : ∀ k s, u s < u k → constantCoeff (Mx k s) = 0 := fun k s h => by
    have h3 := hx s (-u k) (by omega)
    rw [hyc] at h3
    rw [hM0]
    exact hz _ _ h3 k (by omega)
  have heq : ∀ k s, u s = u k → constantCoeff (Mx k s) = if k = s then 1 else 0 := fun k s h => by
    have h3 := hx' s
    have h4 : d s = ∑ k, (if k = s then (1 : L) else 0) • d k := by simp
    rw [hyc, h4, ← Finset.sum_sub_distrib] at h3
    simp only [← sub_smul] at h3
    rw [hM0, ← h]
    exact sub_eq_zero.1 (hz _ _ h3 k (by omega))
  have hdet : IsUnit Mx.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, isUnit_iff_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, h0⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => v k ≠ 0) u (by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
      exact ⟨k, by simpa using hk⟩)
    have h3 := congrFun h0 k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k] at h3
    · change constantCoeff (Mx k k) * v k = 0 at h3
      rw [heq k k rfl, if_pos rfl, one_mul] at h3
      exact (Finset.mem_filter.1 hk).2 h3
    · intro s _ hs
      change constantCoeff (Mx k s) * v s = 0
      by_cases hvs : v s = 0
      · rw [hvs, mul_zero]
      rcases (hmax s (by simpa using hvs)).lt_or_eq with h | h
      · rw [hlt k s h, zero_mul]
      · rw [heq k s h, if_neg (Ne.symm hs), zero_mul]
    · simp
  intro y
  constructor
  · rintro ⟨s, z, f, rfl⟩
    refine ⟨∑ j, f j • e (z j), ?_⟩
    change _ = lines u d _
    rw [lines_sum]
    simp only [he, serAct_lines]
  · rintro ⟨c', rfl⟩
    obtain ⟨f, hf⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det Mx).2 hdet) c'
    refine ⟨r, x, f, ?_⟩
    change lines u d _ = _
    simp only [he, serAct_lines]
    rw [← lines_sum, ← hf]
    congr 1
    funext k
    simp only [Matrix.mulVec, dotProduct, Mx, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
end GlobalTheory.LevelCompare
