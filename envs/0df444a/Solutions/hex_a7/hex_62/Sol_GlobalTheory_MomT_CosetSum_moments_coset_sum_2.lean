-- Prove2me | solution 2 for GlobalTheory.MomT.CosetSum.moments_coset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:26.202488+00:00
-- url     : https://prove2.me/submissions/92432c5a-cc53-47ca-beab-e59786f38fc7

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_d9.hex_5b.Thm_GlobalTheory_MomT_CosetSum_sm
import Theorems.hex_38.hex_0c.Thm_GlobalTheory_MomT_CosetSum_lat
import Theorems.hex_9a.hex_37.Thm_GlobalTheory_MomT_CosetSum_lamC_mul
import Theorems.hex_81.hex_76.Thm_GlobalTheory_MomT_CosetSum_lamC_sum
import Theorems.hex_33.hex_0f.Thm_GlobalTheory_MomT_CosetSum_size
import Theorems.hex_c9.hex_0f.Thm_GlobalTheory_MomT_CosetSum_relIndex_ne
import Theorems.hex_47.hex_7c.Thm_GlobalTheory_MomT_CosetSum_idx
import Theorems.hex_2f.hex_ad.Thm_GlobalTheory_MomT_CosetSum_Wx_sum
import Theorems.hex_e4.hex_ea.Thm_P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229
import Theorems.hex_49.hex_73.Thm_GlobalTheory_MomT_CosetSum_Wx_mul
import Theorems.hex_c1.hex_56.Thm_GlobalTheory_MomT_CosetSum_Wx_add
import Theorems.hex_0a.hex_57.Thm_GlobalTheory_MomT_CosetSum_charsum
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_MomT_CosetSum_prodsum
import Theorems.hex_2f.hex_77.Thm_GlobalTheory_MomT_CosetSum_coc_nsmul
import Theorems.hex_78.hex_0a.Thm_GlobalTheory_MomT_CosetSum_per_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_9a.Thm_GlobalTheory_MomT_ThShape_Wx_mul
import Theorems.hex_54.hex_83.Thm_GlobalTheory_MomT_ThShape_Wx_sum
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_MomT_clo_congr
import Theorems.hex_ea.hex_33.Thm_GlobalTheory_MomT_clo_smul
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_MomT_clo_sum
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum
import Theorems.hex_01.hex_75.Thm_GlobalTheory_T_algebraicNumbers_padicPlaces_facts
import Theorems.hex_25.hex_94.Thm_GlobalTheory_T_exists_lift_halfLattice_rational
import Theorems.hex_a7.hex_e5.Thm_GlobalTheory_T_heisenbergCocycleForm_integral_selfDual
import Theorems.hex_37.hex_9c.Thm_GlobalTheory_T_moments_translate_rationalPoint_unitDenominator
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff
import Theorems.hex_05.hex_07.Thm_GlobalTheory_T_periodLattice_halfLattice_inclusions_splitPrime
import Theorems.hex_af.hex_0c.Thm_GlobalTheory_T_relIndex_eq_of_selfDual_alternating
import Theorems.hex_c1.hex_09.Thm_GlobalTheory_T_theta_movedCosetIndicator_vacuum_shape
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S SG : Finset (HeightOneSpectrum (𝓞 X.E))) (ϖ : 𝓞 X.E) (p g cA : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (N'' : Submodule (𝓞 X.E) (Sp X.E b)) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p]) (un : X.Tau → ℂ_[p]) (κ : ℂ) (F : ℕ), Ctx A a b S SG ϖ p g cA → IsSdLat N → IsSdLat N' → IsSdLat N'' → (∀ y ∈ N', (ϖ : X.E) • y ∈ N'') → (∀ y ∈ N'', star (ϖ : X.E) • y ∈ N') → PtMom A a b lam ι un (star (ϖ : X.E) / (ϖ : X.E)) → κ ∈ TaylorLogMetric.Qbar → ‖TaylorLogMetric.lamC lam κ‖ ^ 2 ≤ (p : ℝ) ^ F → (per A N N'').toAddSubgroup.relIndex (per A N N').toAddSubgroup ∣ p ^ F → (∀ R : Finset (HomE X.E a b), IsReps (per A N N').toAddSubgroup (per A N N'').toAddSubgroup R → ∀ z, ∑ y ∈ R, Wx A y (A.e a b N N') z = ((Real.sqrt (R.card : ℝ) : ℝ) : ℂ) * κ * A.e a b N N'' z) → ∀ J : Finset (HomE X.E a b), IsReps (mulLat (p * g) (homAt S N N')).toAddSubgroup (smulLat (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) (per A N N' ⊓ per A N N'')).toAddSubgroup J → ∀ x ∈ divLat cA (homAt S N N'), x ∈ homAt (divs ϖ) N N' → InIntClosure (per A N N'' : Set (HomE X.E a b)) (fun t m => ((p : ℂ_[p]) ^ F)⁻¹ * ptTab ι un t m) Set.univ fun m => TaylorLogMetric.lamC lam (∑ j ∈ J, jetC A.cD (A.thInd S N N' (p * g) (x + j)) m) := by
  classical
  intro X A a b S SG ϖ p g cA N N' N'' _ lam ι un κ F hctx hN hN' hN'' hn1 hn2 hpt hκ hκ' hk hmove J hJ x hx hx'
  obtain ⟨hAA, b1, b2, b3, b4, -, b6, b7⟩ := GlobalTheory.T.periodLattice_halfLattice_inclusions_splitPrime X A a b S SG ϖ p g cA N N' hctx hN hN'
  obtain ⟨hX, hLa, -, hsm, hp, hϖ, hcop, -, -, hg, hcA⟩ := hctx
  have hLa' := hLa
  obtain ⟨hδ, hne, hS, hAU, hFG, hL⟩ := hLa'
  have hLa0 : A.LaHyp a b ∅ := ⟨hδ, hne, by simp, by simp [Amb.AAUnit], hFG, hL⟩
  obtain ⟨h1, -, h3, h4, -, -, h7, h8⟩ := GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b
  obtain ⟨c1, c2, -⟩ := GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ (hL N N' hN hN').2
  obtain ⟨-, c2'', -⟩ := GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N'' hX hδ (hL N N'' hN hN'').2
  obtain ⟨-, -, f3, -⟩ := GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hFG hAA hN hN'
  obtain ⟨r1, r2, -⟩ := GlobalTheory.T.addSubgroup_reps_existence_card_sum (HomE X.E a b)
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => hp.one_lt.ne' (by simpa [h] using hg)
  have hcA0 : 0 < cA := Nat.pos_of_ne_zero fun h => hp.one_lt.ne' (by simpa [h] using hcA)
  have hσ : star (ϖ : X.E) = (X.conjO ϖ : 𝓞 X.E) := rfl
  rw [hσ] at b1 b2 b4 hn2 hJ
  set σ := X.conjO ϖ with hσd
  have hpE : (p : X.E) = ϖ * σ := by exact_mod_cast congrArg (fun x : 𝓞 X.E => (x : X.E)) hϖ.symm
  have hp' : (p : X.E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hπ0 : (ϖ : X.E) ≠ 0 := fun h => hp' (by rw [hpE, h, zero_mul])
  have hσ0 : (σ : X.E) ≠ 0 := fun h => hp' (by rw [hpE, h, mul_zero])
  have hgE : (g : X.E) ≠ 0 := by exact_mod_cast hg0.ne'
  have m1 := per_smul A N N' N'' _ hn1
  have m2 := per_smul A N N'' N' _ hn2
  set M := per A N N' with hM
  set M'' := per A N N'' with hM''
  set B := halfBO S M (p * g) with hB
  have hanti : ∀ u v : HomE X.E a b, imH A u v = -imH A v u := fun u v => by rw [h3, h3]; ring
  have hBi : ∀ u ∈ B, ∀ v ∈ B, ∃ n : ℤ, imH A u v = n := fun u hu v hv => by
    obtain ⟨n, hn⟩ := b6 u hu v hv
    obtain ⟨k, hk⟩ := b6 v hv u hu
    exact ⟨n - k, by rw [h3, hn, hk]; push_cast; rfl⟩
  obtain ⟨B', B₁, B₂, hB', l1, l2, l3, hs, hu, hrep, hg₂⟩ := lat M M'' B (imH A) ϖ σ p g cA hϖ hcop hp.ne_zero hg hcA
    (fun u v w => (h4 u v w).2.2.2) hanti (fun r u v => (c1 r u v).2) hσ c2 c2'' hBi m1 m2 b1 b2
  have l0 : B' ≤ B.toAddSubgroup := fun y hy => ((hB' y).1 hy).1
  have hb : ∀ y ∈ M, ((g : X.E) * ϖ) • y ∈ B := fun y hy => sm B σ (b1 y hy) (by match_scalars; field_simp)

  have fB : M.toAddSubgroup.relIndex B.toAddSubgroup ≠ 0 := by
    refine relIndex_ne ((g * σ : 𝓞 X.E) : X.E) (by push_cast; exact mul_ne_zero hgE hσ0) M B (fun y hy => sm M ϖ (b2 y hy) ?_)
      (f3 _ fun h => mul_ne_zero hgE hσ0 (by exact_mod_cast congrArg (fun x : 𝓞 X.E => (x : X.E)) h))
    push_cast; match_scalars; field_simp
  have fM : M.toAddSubgroup.relIndex M''.toAddSubgroup ≠ 0 := relIndex_ne (σ : X.E) hσ0 M M'' m2 (f3 _ fun h => hσ0 (by simp [h]))
  have fM' : M''.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne_zero) hk
  obtain ⟨R, hR⟩ := r1 _ _ fB
  obtain ⟨R₁, hR₁⟩ := r1 M.toAddSubgroup B₁ fun h => fB (AddSubgroup.relIndex_eq_zero_of_le_right (l1.trans l0) h)
  obtain ⟨R₂, hR₂⟩ := r1 M.toAddSubgroup B₂ fun h => fB (AddSubgroup.relIndex_eq_zero_of_le_right (l2.trans l0) h)
  have hR' : IsReps M.toAddSubgroup B' (R.filter (· ∈ B')) := by
    refine ⟨fun y hy => (Finset.mem_filter.1 hy).2,
      fun u hu v hv => hR.2.1 u (Finset.mem_filter.1 hu).1 v (Finset.mem_filter.1 hv).1, fun y hy => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hR.2.2 y (l0 hy)
    refine ⟨u, Finset.mem_filter.2 ⟨hu, ?_⟩, hu'⟩
    simpa using sub_mem hy (l3 _ (sub_mem (l0 hy) (hR.1 u hu)) hu')
  have hcard : R₁.card = M''.toAddSubgroup.relIndex M.toAddSubgroup := by
    rw [r2 _ _ _ (hrep R₁ hR₁)]
    exact GlobalTheory.T.relIndex_eq_of_selfDual_alternating _ (imH A) _ _ (fun u v w => (h4 u v w).2.2.1) hanti c2 c2'' fM fM'
  obtain ⟨u, hup, hud⟩ := idx M M'' B _ ϖ _ g p hp hg m1 hb (fun y hy => (b4 y hy).2.2.2)
    (by simpa using f3 (g * ϖ) fun h => mul_ne_zero hgE hπ0 (by exact_mod_cast congrArg (fun x : 𝓞 X.E => (x : X.E)) h)) J hJ
  rw [← hcard] at hud hk

  obtain ⟨t₀, ht₀, ht₀'⟩ := GlobalTheory.T.exists_lift_halfLattice_rational X A a b S N N' cA (p * g) hFG hAA hS hAU hN hN' hcA0 (Nat.mul_pos hp.pos hg0) x hx
  obtain ⟨n, hn0, hnd, hth⟩ := GlobalTheory.T.theta_movedCosetIndicator_vacuum_shape X A a b S N N' cA (p * g) hX hLa hAA hN hN' hcA0 (Nat.mul_pos hp.pos hg0)
  have hγt := b3 x hx hx' t₀ ht₀ ht₀'
  have hCM : (smulLat (((cA * g : ℕ) : X.E) * (σ : X.E)) (M ⊓ M'')).toAddSubgroup ≤ M.toAddSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    exact sm M ((cA * g : ℕ) * σ) hy.1 (by push_cast; rfl)
  have hfix : ∀ y ∈ M.toAddSubgroup, Wx A y (A.e a b N N') = A.e a b N N' := fun y hy =>
    funext fun z => (hL N N' hN hN').1 _ ⟨y, hy, rfl⟩ z
  have hsh : ∀ j ∈ J, A.thInd S N N' (p * g) (x + j) =
      fun z => (n : ℂ)⁻¹ * Wx A (-t₀) (Wx A (-j) fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) z := by
    intro j hj
    have hjA : j ∈ halfAO S M (cA * (p * g)) := by
      obtain ⟨y, hy, rfl⟩ := hJ.1 j hj
      exact (b4 y hy.1).2.1
    rw [Wx_add A (b7 _ (neg_mem ht₀) _ (neg_mem hjA)), ← neg_add]
    refine hth _ (add_mem hx ?_) _ (add_mem ht₀ hjA) (by simpa using ht₀') R hR
    exact Submodule.smul_mem _ (cA : 𝓞 X.E) (b4 j (hCM (hJ.1 j hj))).1
  have hsmooth : ∀ j ∈ J, ∀ k : ℕ, ContDiff ℂ k (A.thInd S N N' (p * g) (x + j)) := by
    intro j hj k
    rw [hsh j hj]
    exact contDiff_const.mul (h7 _ _ (h7 _ _ fun k => ContDiff.sum fun y _ => h7 _ _ (hsm N N' hN hN') k) k)
  set ζ : HomE X.E a b → ℂ := fun y => Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (coc A (-t₀) y : ℂ)) with hζ
  have hsum : (fun z => ∑ j ∈ J, 1 * A.thInd S N N' (p * g) (x + j) z) = fun z => ∑ y ∈ R₂,
      ((n : ℂ)⁻¹ * J.card * (((Real.sqrt (R₁.card : ℝ) : ℝ) : ℂ) * κ) * ζ y) * Wx A (-t₀ + y) (A.e a b N N'') z := by
    funext z
    rw [Finset.sum_congr rfl fun j hj => by rw [one_mul, hsh j hj], ← Finset.mul_sum, ← Wx_sum',
      funext (charsum A _ M.toAddSubgroup B.toAddSubgroup _ _ B' hfix hCM ?_ hBi ?_ J R hJ hR.1), Wx_mul,
      funext (prodsum A _ _ _ _ B' B₁ B₂ hfix (fun u hu v hv => b6 u (l0 hu) v (l0 hv)) l1 l2 hs hu _ R₁ R₂ hR' hR₁ hR₂
        (hmove R₁ (hrep R₁ hR₁))), Wx_sum, Finset.mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [h1]; ring
    · rintro _ ⟨y, hy, rfl⟩ hZ
      obtain ⟨m, hm, rfl⟩ := (b4 y hy.1).2.2.2.1 hZ
      refine sm B (cA * σ) (hb m hm) ?_
      change (((cA * g : ℕ) : X.E) * (σ : X.E)) • ((ϖ : X.E) • m) = _
      push_cast; module
    · intro y
      rw [hB']
      refine and_congr_right fun _ => ⟨?_, fun h m hm => h _ ⟨m, hm, rfl⟩⟩
      rintro h _ ⟨m, hm, rfl⟩
      exact h m hm
  have hunit : ∀ y ∈ R₂, _ := fun y hy => GlobalTheory.T.moments_translate_rationalPoint_unitDenominator X A a b ϖ p N N'' lam ι un hX hLa0 hAA hsm hϖ hcop hN hN'' hpt
    (-t₀ + y) (cA * g) (Nat.Coprime.mul_left hcA hg) (by
      have := m1 _ (add_mem (neg_mem hγt) (sm M cA (hg₂ y (hR₂.1 y hy)) rfl))
      convert this using 1
      push_cast; module)
  have hroot : ∀ y ∈ R₂, ζ y ∈ TaylorLogMetric.Qbar ∧ ‖TaylorLogMetric.lamC lam (ζ y)‖ = 1 := by
    intro y hy
    have e0 : ((g * p * (cA * g) : ℕ) : X.E) • (-t₀) ∈ B := by
      refine sm B σ (hb _ (neg_mem hγt)) ?_
      push_cast; rw [hpE]; module
    obtain ⟨k, hk⟩ := b6 _ e0 y (l0 (l2 (hR₂.1 y hy)))
    rw [coc_nsmul] at hk
    have hne : ((g * p * (cA * g) : ℕ) : ℝ) ≠ 0 := by
      have := hp.pos
      positivity
    have e1 : coc A (-t₀) y = (((k : ℚ) / (g * p * (cA * g) : ℕ) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, eq_div_iff hne, ← hk, mul_comm]
    simp only [hζ]
    rw [e1]
    exact (GlobalTheory.T.algebraicNumbers_padicPlaces_facts X.K p A.σ₀ ι).2.2 lam _
  have hsz := fun y hy => size lam κ (ζ y) F n J.card R₁.card u hκ hκ' (hroot y hy).1 (hroot y hy).2 hn0 hk hup (hnd.trans hud)
  have hp0 : ((p : ℂ_[p]) ^ F)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  refine clo_congr (clo_sum R₂ _ fun y hy => clo_smul (hunit y hy).2 _ _ hp0 (hsz y hy).2) le_rfl le_rfl fun m _ => ?_
  have e1 := h8 _ J (fun _ => 1) (fun j => A.thInd S N N' (p * g) (x + j)) hsmooth m
  rw [hsum, h8 _ R₂ _ (fun y => Wx A (-t₀ + y) (A.e a b N N'')) (fun y _ => h7 _ _ (hsm N N'' hN hN''))] at e1
  simp only [one_mul] at e1
  rw [← e1, lamC_sum lam _ _ fun y hy => mul_mem (hsz y hy).1 ((hunit y hy).1 m)]
  exact Finset.sum_congr rfl fun y hy => lamC_mul lam (hsz y hy).1 ((hunit y hy).1 m)
end GlobalTheory.MomT.CosetSum
