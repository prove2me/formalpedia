-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.trans_of_stages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:22:43.475236+00:00
-- url     : https://prove2.me/submissions/40ff7f64-445f-474f-8ce4-3edd91796d58

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_17.hex_6f.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_norm_iota_sq
import Theorems.hex_b4.hex_54.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_norm_comp_le
import Theorems.hex_68.hex_de.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_sum_psi_real
import Theorems.hex_db.hex_4c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_opLe_key
import Theorems.hex_6b.hex_9e.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_iota_mem_span
import Theorems.hex_58.hex_5d.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_iota_smul_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (h1 : TrDualVec) (h2 : TrTraceDual) (h3 : TrScale) [FiniteDimensional K V]
    (M : Submodule (𝓞 K) V) (hM : Submodule.span K (M : Set V) = ⊤) (Hm : Herm N2 dH) (hc : Hm.Conj)
    (Ctr : ℝ) (hC : ((finrank K V * finrank ℚ K : ℕ) : ℝ) < Ctr) : Trans M Hm Ctr := by
  intro Λ hΛ hlow
  classical
  let E : Submodule ℝ (TrW K dH) := Submodule.span ℝ (tr_iota Hm '' (M : Set V))
  let L : Submodule ℤ E :=
    AddSubgroup.toIntSubmodule ((M.toAddSubgroup.map (tr_iota Hm)).comap E.subtype.toAddMonoidHom)
  have hLmem : ∀ x : E, x ∈ L ↔ ∃ f ∈ M, tr_iota Hm f = (x : TrW K dH) := by
    intro x
    exact Iff.rfl
  have hLset : (L : Set E) = ((↑) : E → TrW K dH) ⁻¹' (tr_iota Hm '' (M : Set V)) := by
    ext x
    exact hLmem x
  have hspanL : Submodule.span ℝ (L : Set E) = ⊤ := by
    rw [hLset]
    exact Submodule.span_span_coe_preimage
  have hlowL : ∀ x ∈ L, x ≠ 0 → Λ ≤ ‖x‖ := by
    intro x hx hx0
    obtain ⟨f, hf, hfx⟩ := (hLmem x).1 hx
    have hf0 : f ≠ 0 := by
      rintro rfl
      apply hx0
      apply Subtype.ext
      rw [← hfx, map_zero]
      rfl
    have h := hlow f hf hf0
    rw [← tr_norm_iota_sq Hm f, hfx] at h
    exact (pow_le_pow_iff_left₀ hΛ.le (norm_nonneg _) two_ne_zero).1 h
  have hfr : finrank ℝ E ≤ finrank K V * finrank ℚ K := by
    have hle : E ≤ Submodule.span ℝ (Set.range fun p : Fin (finrank K V) × Fin (finrank ℚ K) =>
        tr_iota Hm ((Module.finBasis ℚ K p.2) • (Module.finBasis K V p.1))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨f, _, rfl⟩
      exact tr_iota_mem_span Hm f
    refine (Submodule.finrank_mono hle).trans ?_
    refine (finrank_range_le_card _).trans ?_
    simp
  have hB : (finrank ℝ E : ℝ) / Λ < Ctr / Λ := by
    refine div_lt_div_of_pos_right ?_ hΛ
    refine lt_of_le_of_lt ?_ hC
    exact_mod_cast hfr
  obtain ⟨y, hyli, hyint, hynorm⟩ := h1 E L hspanL Λ hΛ hlowL (Ctr / Λ) hB

  have hint : ∀ j, ∀ f ∈ M, ∃ z : ℤ, inner ℝ (tr_iota Hm f) (y j : TrW K dH) = (z : ℝ) := by
    intro j f hf
    exact hyint j ⟨tr_iota Hm f, Submodule.subset_span ⟨f, hf, rfl⟩⟩ ((hLmem _).2 ⟨f, hf, rfl⟩)
  have hrat : ∀ j (f : V), ∃ q : ℚ, (q : ℝ) = inner ℝ (tr_iota Hm f) (y j : TrW K dH) := by
    intro j f
    obtain ⟨m, hm0, hmM⟩ := h3 K V M hM f
    obtain ⟨z, hz⟩ := hint j _ hmM
    rw [tr_iota_smul_int, real_inner_smul_left] at hz
    have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    refine ⟨(z : ℚ) / m, ?_⟩
    push_cast
    rw [← hz]
    field_simp
  choose lf hlf using hrat
  let ℓ : Fin (finrank ℝ E) → V →+ ℚ := fun j =>
    { toFun := lf j
      map_zero' := by
        have : ((lf j 0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by rw [hlf, map_zero, inner_zero_left]; simp
        exact_mod_cast this
      map_add' := fun f g => by
        have : ((lf j (f + g) : ℚ) : ℝ) = ((lf j f + lf j g : ℚ) : ℝ) := by
          push_cast
          rw [hlf, hlf, hlf, map_add, inner_add_left]
        exact_mod_cast this }
  choose cf hcf using fun j => h2 K V (ℓ j)
  have hcf' : ∀ j g, ((Algebra.trace ℚ K (cf j g) : ℚ) : ℝ) = inner ℝ (tr_iota Hm g) (y j : TrW K dH) := by
    intro j g
    rw [hcf j g]
    exact hlf j g
  have hiotaE : ∀ f : V, tr_iota Hm f ∈ E := by
    intro f
    obtain ⟨m, hm0, hmM⟩ := h3 K V M hM f
    have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have h : tr_iota Hm ((m : K) • f) ∈ E := Submodule.subset_span ⟨_, hmM, rfl⟩
    rw [tr_iota_smul_int] at h
    have h' := E.smul_mem (m : ℝ)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hm0', one_smul] at h'
  refine ⟨finrank ℝ E, cf, ?_, ?_, ?_⟩
  ·
    have hco : (Submodule.span K (Set.range cf)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_dualCoannihilator] at hf
      have hz : ∀ j, inner ℝ (tr_iota Hm f) (y j : TrW K dH) = 0 := by
        intro j
        rw [← hcf' j f, hf (cf j) (Submodule.subset_span ⟨j, rfl⟩)]
        simp
      have htop : Submodule.span ℝ (Set.range y) = ⊤ :=
        hyli.span_eq_top_of_card_eq_finrank' (by simp)
      have hzero : (⟨tr_iota Hm f, hiotaE f⟩ : E) = 0 := by
        have hall : ∀ x : E, inner ℝ (⟨tr_iota Hm f, hiotaE f⟩ : E) x = 0 := by
          intro x
          have hx : x ∈ Submodule.span ℝ (Set.range y) := htop ▸ Submodule.mem_top
          induction hx using Submodule.span_induction with
          | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz j
          | zero => exact inner_zero_right _
          | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
          | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
        exact inner_self_eq_zero.1 (hall _)
      have hi0 : tr_iota Hm f = 0 := congrArg Subtype.val hzero
      by_contra hf0
      have hf0' : f ≠ 0 := hf0
      obtain ⟨m, hm0, hmM⟩ := h3 K V M hM f
      have hmK : (m : K) ≠ 0 := by exact_mod_cast hm0
      have hne : (m : K) • f ≠ 0 := smul_ne_zero hmK hf0'
      have h := hlow _ hmM hne
      rw [← tr_norm_iota_sq Hm, tr_iota_smul_int, hi0, smul_zero, norm_zero] at h
      nlinarith [pow_pos hΛ 2]
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (Set.range cf))
    rw [hco, Submodule.dualAnnihilator_bot] at h
    exact h.symm
  · intro j f hf a
    have haf : (a : K) • f ∈ M := by
      rw [algebraMap_smul]
      exact M.smul_mem a hf
    obtain ⟨z, hz⟩ := hint j _ haf
    refine ⟨z, ?_⟩
    have : ((Algebra.trace ℚ K ((a : K) * cf j f) : ℚ) : ℝ) = ((z : ℚ) : ℝ) := by
      rw [← smul_eq_mul, ← map_smul, hcf', hz]
      simp
    exact_mod_cast this
  · intro σ j
    refine ⟨tr_comp (y j : TrW K dH) σ, (tr_norm_comp_le _ _).trans (hynorm j), fun f => ?_⟩
    exact tr_opLe_key Hm (y j : TrW K dH) (fun g => tr_sum_psi_real Hm hc (M : Set V) (y j).2 g) (cf j)
      (hcf' j) σ f
end Formalism.MainNotions.Gaps.SizeBoundsAlt
