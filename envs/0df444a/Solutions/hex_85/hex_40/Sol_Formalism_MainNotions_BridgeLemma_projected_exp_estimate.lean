-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.projected_exp_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:32.422656+00:00
-- url     : https://prove2.me/submissions/d0a4b9ba-545b-4ccc-a5ca-f7a2871dba8e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_16.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_hermitian_of_mem_p
import Theorems.hex_75.hex_08.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_mem
import Theorems.hex_ad.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_fix
import Theorems.hex_84.hex_94.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_norm_le
import Theorems.hex_b4.hex_e4.Thm_Formalism_MainNotions_BridgeLemma_weight_one_based_eq
import Theorems.hex_97.hex_82.Thm_Formalism_MainNotions_BridgeLemma_inner_integral_pull
import Theorems.hex_6a.hex_45.Thm_Formalism_MainNotions_BridgeLemma_weight_at_zero_eq_one
import Theorems.hex_b3.hex_29.Thm_Formalism_MainNotions_BridgeLemma_one_based_param_succ
import Theorems.hex_26.hex_07.Thm_Formalism_MainNotions_BridgeLemma_compact_block_diagonal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_96.hex_36.Thm_Formalism_HermitianLatticeCounting_Final_S7_decay_right_side
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (ε : Fin n → Bool) (lam : Fin n → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hrep : IsURepOn (UJset ε) σ) (E : H →L[ℂ] H)
    (S : Submodule ℂ H) (hE : IsOrthProjOnto E S) (w : H) (dn : ℕ) (h : ℝ) (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : Formalism.REAL.inP ε X)
    (hFX : E ∘L σ (NormedSpace.exp X) ∘L E = (dn : ℂ) • ∫ kk, d30f ε lam σ w X kk ∂(Formalism.REAL.muK ε))
    (hF0 : E ∘L σ (NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ)) ∘L E =
      (dn : ℂ) • ∫ kk, d30f ε lam σ w 0 kk ∂(Formalism.REAL.muK ε)) :
    ‖E ∘L σ (NormedSpace.exp X) ∘L E‖ ≤ decBound (min (pOf ε) (qOf ε)) h X := by
  have hbpos : 0 ≤ decBound (min (pOf ε) (qOf ε)) h X := (Real.exp_pos _).le
  have hE0 : E ∘L σ (NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℂ)) ∘L E = E := by
    rw [NormedSpace.exp_zero, hrep.1.1]
    exact hE.1
  by_cases hi0 : Integrable (d30f ε lam σ w 0) (Formalism.REAL.muK ε)
  swap
  · have hz : E = 0 := by rw [← hE0, hF0, integral_undef hi0, smul_zero]
    rw [hz]
    simpa using hbpos
  by_cases hiX : Integrable (d30f ε lam σ w X) (Formalism.REAL.muK ε)
  swap
  · rw [hFX, integral_undef hiX, smul_zero, norm_zero]; exact hbpos
  have hBmem : ∀ y, (E ∘L σ (NormedSpace.exp X) ∘L E) y ∈ S := fun y => orth_proj_mem hE _
  let A : S →L[ℂ] S := ((E ∘L σ (NormedSpace.exp X) ∘L E).codRestrict S hBmem) ∘L S.subtypeL
  let sd : ℂ := ((Real.sqrt dn : ℝ) : ℂ)
  let v : Formalism.REAL.KG ε → S := fun kk => ⟨E (sd • σ (Formalism.REAL.toMK kk) w), orth_proj_mem hE _⟩
  have hsd : sd * sd = (dn : ℂ) := by
    show ((Real.sqrt dn : ℝ) : ℂ) * ((Real.sqrt dn : ℝ) : ℂ) = (dn : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hv1 : ∀ (x : S) kk, inner ℂ x (v kk) = sd * ⟪(x : H), σ (Formalism.REAL.toMK kk) w⟫_ℂ := by
    intro x kk
    rw [Submodule.coe_inner]
    show ⟪(x : H), E (sd • σ (Formalism.REAL.toMK kk) w)⟫_ℂ = _
    rw [← hE.2.1, orth_proj_fix hE x.2, inner_smul_right]
  have hv2 : ∀ (y : S) kk, inner ℂ (v kk) y = sd * ⟪σ (Formalism.REAL.toMK kk) w, (y : H)⟫_ℂ := by
    intro y kk
    rw [Submodule.coe_inner]
    show ⟪E (sd • σ (Formalism.REAL.toMK kk) w), (y : H)⟫_ℂ = _
    rw [hE.2.1, orth_proj_fix hE y.2, inner_smul_left]
    show (starRingEnd ℂ) ((Real.sqrt dn : ℝ) : ℂ) * _ = _
    rw [Complex.conj_ofReal]
  have gen : ∀ X' : Matrix (Fin n) (Fin n) ℂ, Integrable (d30f ε lam σ w X') (Formalism.REAL.muK ε) → ∀ x y : S,
      ⟪(x : H), ((dn : ℂ) • ∫ kk, d30f ε lam σ w X' kk ∂(Formalism.REAL.muK ε)) (y : H)⟫_ℂ =
        ∫ kk, ((wtF lam X' (Formalism.REAL.toMK kk) : ℝ) : ℂ) * (inner ℂ x (v kk) * inner ℂ (v kk) y)
          ∂(Formalism.REAL.muK ε) := by
    intro X' hi x y
    rw [_root_.smul_apply, inner_smul_right, inner_integral_pull ε lam σ w X' hi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with kk
    rw [hv1, hv2, ← hsd]
    ring
  have key := Formalism.HermitianLatticeCounting.Final.S7.decay_right_side n ε (oneBasedParam lam) h (Formalism.REAL.KG ε) S (Formalism.REAL.muK ε)
    (fun kk => Formalism.REAL.toMK kk) v X A
    (by
      intro i h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [one_based_param_succ lam ⟨j + 1, h2⟩, one_based_param_succ lam ⟨j, by omega⟩]
      exact hlam.1 (Fin.lt_def.2 (by simp)))
    (by
      intro a b hba hne
      rw [one_based_param_succ, one_based_param_succ]
      have h1 := hgap a b hne
      have h2 : lam a < lam b := hlam.1 hba
      rw [abs_of_neg (by linarith)] at h1
      linarith)
    (fun kk => ⟨kk.2.1, fun a b hab => compact_block_diagonal ε _ kk.2 a b hab⟩)
    (hermitian_of_mem_p ε X hX).1 (hermitian_of_mem_p ε X hX).2
    (by
      intro x y
      have h1 := gen 0 hi0 x y
      rw [← hF0, hE0, orth_proj_fix hE y.2] at h1
      rw [Submodule.coe_inner, h1]
      apply integral_congr_ae
      filter_upwards with kk
      rw [weight_at_zero_eq_one lam _ kk.2.1]
      simp)
    (by
      intro x y
      have h1 := gen X hiX x y
      rw [← hFX] at h1
      rw [Submodule.coe_inner]
      show ⟪(x : H), (E ∘L σ (NormedSpace.exp X) ∘L E) (y : H)⟫_ℂ = _
      rw [h1]
      apply integral_congr_ae
      filter_upwards with kk
      show _ = ((∏ i ∈ Ico 1 n, (Formalism.NuclearRankWeightBounds.D.lead ((Formalism.REAL.toMK kk).conjTranspose * NormedSpace.exp X *
        Formalism.REAL.toMK kk) i).re ^ (-(oneBasedParam lam i - oneBasedParam lam (i + 1) + 1)) : ℝ) : ℂ) * _
      rw [weight_one_based_eq lam X _ kk.2.1])
  have hAB : ‖E ∘L σ (NormedSpace.exp X) ∘L E‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro y
    have e1 : (E ∘L σ (NormedSpace.exp X) ∘L E) y = ((A ⟨E y, orth_proj_mem hE y⟩ : S) : H) := by
      show E (σ (NormedSpace.exp X) (E y)) = E (σ (NormedSpace.exp X) (E (E y)))
      rw [orth_proj_fix hE (orth_proj_mem hE y)]
    rw [e1]
    refine le_trans (A.le_opNorm ⟨E y, orth_proj_mem hE y⟩) ?_
    exact mul_le_mul_of_nonneg_left (orth_proj_norm_le hE y) (norm_nonneg A)
  refine le_trans hAB (le_of_le_of_eq key ?_)
  unfold Formalism.HermitianLatticeCounting.S7.decExp decBound Formalism.NuclearRankWeightBounds.D.hs Formalism.NuclearRankWeightBounds.D.q0 pOf qOf Formalism.REAL.hs
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  ring
end Formalism.MainNotions.BridgeLemma
