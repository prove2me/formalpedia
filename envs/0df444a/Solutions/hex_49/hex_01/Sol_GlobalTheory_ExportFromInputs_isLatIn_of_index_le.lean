-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.isLatIn_of_index_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:46:56.793194+00:00
-- url     : https://prove2.me/submissions/8401a7de-23aa-4cfd-9d73-ab83544d2108

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_89.hex_77.Thm_GlobalTheory_ExportFromInputs_isLatIn_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_49.Thm_GlobalTheory_LengthCommensurable_sup
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_relLength_ne_top_of_isLatIn
import Theorems.hex_54.hex_10.Thm_GlobalTheory_sIdx_add_and_mono
import Theorems.hex_55.hex_72.Thm_GlobalTheory_sIdx_eq_signedLength_div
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W]
    [Module R W] (l : ℕ) (hl0 : (l : R) ≠ 0) (hl : ¬ IsUnit (l : R)) {V B T : Submodule R W} {C : ℝ}
    (hB : IsLatIn B V) (hfg : T.FG) (hle : T ≤ V) (H : ∀ T', IsLatIn T' V → T ≤ T' → sIdx l B T' ≤ C) :
    IsLatIn T V := by
  let P : ℕ → Submodule R W := fun n => B.map ((l : R) ^ n • LinearMap.id)
  have hP : ∀ n, IsLatIn (P n) V := fun n => isLatIn_smul hB (pow_ne_zero n hl0)
  have hL : ∀ n, IsLatIn (T ⊔ P n) V := fun n =>
    ⟨hfg.sup (hP n).1, sup_le hle (hP n).2.1, fun x hx =>
      ((hP n).2.2 x hx).imp fun c hc => ⟨hc.1, Submodule.mem_sup_right hc.2⟩⟩
  have hstep : ∀ n, P (n + 1) ≤ Ideal.span {(l : R)} • P n := by
    rintro n _ ⟨x, hx, rfl⟩
    show (l : R) ^ (n + 1) • x ∈ _
    rw [pow_succ', mul_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨x, hx, rfl⟩
  have hanti : ∀ n, T ⊔ P (n + 1) ≤ T ⊔ P n := fun n =>
    sup_le_sup_left ((hstep n).trans Submodule.smul_le_right) _
  by_contra hT
  have hne : ∀ n, ¬ T ⊔ P n ≤ T ⊔ P (n + 1) := by
    intro n h
    have h1 : P n ≤ T := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {(l : R)}) (hP n).1 ?_
        (le_sup_right.trans (h.trans (sup_le_sup_left (hstep n) _)))
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.span_singleton_le_iff_mem]
      exact hl
    exact hT ⟨hfg, hle, fun x hx => ((hP n).2.2 x hx).imp fun c hc => ⟨hc.1, h1 hc.2⟩⟩
  set e : ℝ := ((IsDiscreteValuationRing.addVal R (l : R)).toNat : ℝ) with he
  have hepos : 0 < e := by
    rw [he, Nat.cast_pos, Nat.pos_iff_ne_zero, Ne, ENat.toNat_eq_zero, not_or,
      IsDiscreteValuationRing.addVal_eq_zero_iff, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact ⟨hl, hl0⟩
  have hone : ∀ n, 1 / e ≤ sIdx l (T ⊔ P n) (T ⊔ P (n + 1)) := by
    intro n
    rw [sIdx_eq_signedLength_div, ← he]
    refine div_le_div_of_nonneg_right ?_ hepos.le
    have h1 := relLength_ne_top_of_isLatIn (hL n) (hL (n + 1))
    have h2 : relLength (T ⊔ P (n + 1)) (T ⊔ P n) = 0 := relLength_eq_zero_iff.2 (hanti n)
    have h3 : relLength (T ⊔ P n) (T ⊔ P (n + 1)) ≠ 0 := fun h => hne n (relLength_eq_zero_iff.1 h)
    have h4 : (relLength (T ⊔ P n) (T ⊔ P (n + 1))).toNat ≠ 0 := by
      rw [Ne, ENat.toNat_eq_zero, not_or]; exact ⟨h3, h1⟩
    rw [signedLength, h2]
    have : (1 : ℤ) ≤ ((relLength (T ⊔ P n) (T ⊔ P (n + 1))).toNat : ℤ) := by omega
    simpa using Nat.one_le_iff_ne_zero.2 h4
  have hgrow : ∀ n : ℕ, sIdx l B (T ⊔ P 0) + n * (1 / e) ≤ sIdx l B (T ⊔ P n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(sIdx_add_and_mono R _ l _ _ _ _ hB (hL n) (hL (n + 1))).1]
      have := hone n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - sIdx l B (T ⊔ P 0)) / (1 / e))
  rw [div_lt_iff₀ (by positivity)] at hn
  have := hgrow n
  have := H _ (hL n) le_sup_left
  linarith
end GlobalTheory.ExportFromInputs
