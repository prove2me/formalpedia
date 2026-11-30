-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.log_sup_sum_le_of_nonvanishing_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:18.375502+00:00
-- url     : https://prove2.me/submissions/52e0ae16-af1a-4365-b440-7790b8a1edbf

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
import Theorems.hex_a6.hex_52.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_quadratic_mean_of_log_average
import Theorems.hex_87.hex_73.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_deepCore
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (M : Submodule (𝓞 K) V) {ρ : ℕ} (z : Fin ρ → (ι →₀ ℕ) →₀ V)
    (c : HeightOneSpectrum (𝓞 K) → ℝ) (hc0 : ∀ la, 0 ≤ c la) (hG : GaussLe M z c)
    (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0)
    {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) (Ctr : ℝ) (hCtr : 0 < Ctr) (hT : Trans M Hm Ctr)
    (sup : (K →+* ℂ) → V → ℝ) (hsup : ∀ σ f, f ≠ 0 → 0 < sup σ f) (A0 Pd : ℝ)
    (hLAM : ∀ f ∈ M, f ≠ 0 → -A0 ≤ (∑ σ : K →+* ℂ, Real.log (sup σ f)) / (Fintype.card (K →+* ℂ) : ℝ))
    (hS2 : ∀ σ f, sup σ f ^ 2 ≤ Real.exp Pd * N2 σ f ^ 2)
    (a0 lrw : ℝ) (mx : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → Fin ρ → ℝ)
    (hE : ∀ σ k, ∑ γ ∈ (z k).support, N2 σ (z k γ) ≤ Real.exp (a0 * (lrw + mx σ) + S σ k))
    (LamW Lam0 : ℝ) (ha0 : 0 ≤ a0)
    (hLW : (∑ σ, mx σ) / (Fintype.card (K →+* ℂ) : ℝ) ≤ LamW)
    (hL0 : ∀ k, (∑ σ, S σ k) / (Fintype.card (K →+* ℂ) : ℝ) ≤ Lam0) :
    Summable (fun la => c la * lnN la) ∧
      ∑' la, c la * lnN la ≤ ρ * ((finrank ℚ K : ℝ) * (a0 * (LamW + lrw) + Lam0 + (A0 + Pd / 2) +
        (Real.log Ctr - Real.log (finrank ℚ K : ℝ) / 2)) + Real.log |((discr K : ℤ) : ℝ)|) := by
  classical
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = (finrank ℚ K : ℝ) := by rw [Embeddings.card K ℂ]
  have hn : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  rw [hcard] at hLW hL0
  set n : ℝ := (finrank ℚ K : ℝ) with hndef
  set Λ : ℝ := Real.sqrt n * Real.exp (-(A0 + Pd / 2)) with hΛ
  have hΛ0 : 0 < Λ := mul_pos (Real.sqrt_pos.mpr hn) (Real.exp_pos _)
  have hlam : ∀ f ∈ M, f ≠ 0 → Λ ^ 2 ≤ ∑ σ : K →+* ℂ, N2 σ f ^ 2 := by
    intro f hf hf0
    have := quadratic_mean_of_log_average (fun σ : K →+* ℂ => sup σ f) (fun σ => N2 σ f) (fun σ => hsup σ f hf0) A0 Pd
      (hLAM f hf hf0) (fun σ => hS2 σ f)
    rwa [hcard] at this
  obtain ⟨m, cf, hspan, hcod, hop⟩ := hT Λ hΛ0 hlam
  obtain ⟨hS, hb⟩ := deepCore M z c hc0 hG hW Hm cf hspan hcod (Ctr / Λ) (div_pos hCtr hΛ0) hop
    (fun σ k => a0 * (lrw + mx σ) + S σ k) hE
  refine ⟨hS, hb.trans ?_⟩
  have hlogB : Real.log (Ctr / Λ) = Real.log Ctr - Real.log n / 2 + (A0 + Pd / 2) := by
    rw [Real.log_div hCtr.ne' hΛ0.ne', hΛ, Real.log_mul (Real.sqrt_pos.mpr hn).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hn.le, Real.log_exp]
    ring
  have e1 : ∑ σ : K →+* ℂ, ((ρ : ℝ) * Real.log (Ctr / Λ) + ∑ k, (a0 * (lrw + mx σ) + S σ k)) =
      n * (ρ * Real.log (Ctr / Λ)) + ρ * (a0 * (n * lrw + ∑ σ, mx σ)) + ∑ k, ∑ σ, S σ k := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hcard]
    rw [Finset.sum_comm]
    ring
  rw [e1, hlogB]
  have h1 : ∑ σ, mx σ ≤ n * LamW := by rw [div_le_iff₀ hn] at hLW; linarith
  have h2 : ∑ k, ∑ σ, S σ k ≤ ρ * (n * Lam0) := by
    calc ∑ k, ∑ σ, S σ k ≤ ∑ _k : Fin ρ, n * Lam0 := Finset.sum_le_sum fun k _ => by
          have := hL0 k; rw [div_le_iff₀ hn] at this; linarith
      _ = ρ * (n * Lam0) := by simp
  have h3 : (ρ : ℝ) * (a0 * (n * lrw + ∑ σ, mx σ)) ≤ ρ * (a0 * (n * lrw + n * LamW)) := by
    have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    gcongr
  nlinarith [h2, h3]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
