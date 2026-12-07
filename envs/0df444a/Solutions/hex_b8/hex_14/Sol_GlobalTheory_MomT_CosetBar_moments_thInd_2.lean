-- Prove2me | solution 2 for GlobalTheory.MomT.CosetBar.moments_thInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:24.054517+00:00
-- url     : https://prove2.me/submissions/3e655c9e-d2aa-4f6a-a04e-c43e22519c81

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Theorems.hex_9e.hex_91.Thm_GlobalTheory_MomT_CosetBar_mem_scl
import Theorems.hex_3e.hex_3b.Thm_GlobalTheory_MomT_CosetBar_mem_of_coprime
import Theorems.hex_9d.hex_6b.Thm_GlobalTheory_MomT_CosetBar_nat_smul_mem
import Theorems.hex_0f.hex_1f.Thm_GlobalTheory_MomT_CosetBar_relIndex_ne_zero_of_smul
import Theorems.hex_4a.hex_ef.Thm_GlobalTheory_MomT_CosetBar_relIndex_scl_nat
import Theorems.hex_c9.hex_5b.Thm_GlobalTheory_MomT_CosetBar_scl_scl
import Theorems.hex_f2.hex_92.Thm_GlobalTheory_MomT_CosetBar_relIndex_dvd
import Theorems.hex_8c.hex_2c.Thm_GlobalTheory_MomT_CosetBar_rat_of_biadd
import Theorems.hex_4f.hex_37.Thm_GlobalTheory_MomT_CosetBar_lamC_mul
import Theorems.hex_59.hex_e4.Thm_GlobalTheory_MomT_CosetBar_lamC_sum
import Theorems.hex_ad.hex_9d.Thm_GlobalTheory_MomT_CosetBar_norm_lamC_ratio
import Theorems.hex_9b.hex_01.Thm_GlobalTheory_MomT_CosetBar_Wx_sum
import Theorems.hex_50.hex_1f.Thm_GlobalTheory_MomT_CosetBar_Wx_Wx_of_int
import Theorems.hex_8c.hex_bd.Thm_GlobalTheory_MomT_CosetBar_Wx_neg_add
import Theorems.hex_ba.hex_dc.Thm_GlobalTheory_MomT_CosetBar_clo_class
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_54.hex_83.Thm_GlobalTheory_MomT_ThShape_Wx_sum
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_MomT_ThShape_nat_smul_mem
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_MomT_clo_congr
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_MomT_clo_sum
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum
import Theorems.hex_01.hex_75.Thm_GlobalTheory_T_algebraicNumbers_padicPlaces_facts
import Theorems.hex_25.hex_94.Thm_GlobalTheory_T_exists_lift_halfLattice_rational
import Theorems.hex_a7.hex_e5.Thm_GlobalTheory_T_heisenbergCocycleForm_integral_selfDual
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
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
namespace GlobalTheory.MomT.CosetBar
theorem _root_.solution : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S SG : Finset (HeightOneSpectrum (𝓞 X.E))) (ϖ : 𝓞 X.E) (p g cA : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p]) (un : X.Tau → ℂ_[p]), Ctx A a b S SG ϖ p g cA → IsSdLat N → IsSdLat N' → PtMom A a b lam ι un ((ϖ : X.E) / star (ϖ : X.E)) → ∀ x ∈ divLat cA (homAt S N N'), x ∈ homAt (divs ϖ) N N' → (∀ m, jetC A.cD (A.thInd S N N' (p * g) x) m ∈ TaylorLogMetric.Qbar) ∧ InIntClosure {t | t - x ∈ mulLat p (homAt (divs ϖ) N N')} (ptTab ι un) Set.univ fun m => TaylorLogMetric.lamC lam (jetC A.cD (A.thInd S N N' (p * g) x) m) := by
  classical
  intro X A a b S SG ϖ p g cA N N' _ lam ι un hC hN hN' hP x hx hxϖ
  obtain ⟨hA0, b1, b2, b3, -, b5, b6, -⟩ := GlobalTheory.T.periodLattice_halfLattice_inclusions_splitPrime X A a b S SG ϖ p g cA N N' hC hN hN'
  obtain ⟨hX, hL, -, hsm, hp, hϖ, -, hS, -, hg, hcA⟩ := hC
  have hL' := hL
  obtain ⟨hδ, -, hconj, hAU, hFG, hfacts⟩ := hL'
  obtain ⟨hfix, hLa⟩ := hfacts N N' hN hN'
  obtain ⟨-, hfull, hfin0, -⟩ := GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hFG hA0 hN hN'
  obtain ⟨hadj', hsd, -⟩ := GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hLa
  obtain ⟨-, -, h3, h4, h5, -, h7, h8⟩ := GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b
  obtain ⟨r1, r2, r3, -, -⟩ := GlobalTheory.T.addSubgroup_reps_existence_card_sum (HomE X.E a b)
  have hroot := (GlobalTheory.T.algebraicNumbers_padicPlaces_facts X.K p A.σ₀ ι).2.2 lam
  have hadj : ∀ (r : X.E) (x y : HomE X.E a b), imH A (r • x) y = imH A x (star r • y) := fun r x y => (hadj' r x y).2
  have pos : ∀ k : ℕ, Nat.Coprime k p → 0 < k := fun k hk => Nat.pos_of_ne_zero (by
    rintro rfl
    exact hp.one_lt.ne' (by simpa using hk))
  have hg0 := pos g hg
  have hcA0 := pos cA hcA
  have hpg0 : 0 < p * g := Nat.mul_pos hp.pos hg0
  obtain ⟨t, ht, htx⟩ := GlobalTheory.T.exists_lift_halfLattice_rational X A a b S N N' cA (p * g) hFG hA0 hconj hAU hN hN' hcA0 hpg0 x hx
  obtain ⟨n, hn0, hnd, hth⟩ := GlobalTheory.T.theta_movedCosetIndicator_vacuum_shape X A a b S N N' cA (p * g) hX hL hA0 hN hN' hcA0 hpg0
  replace hth := hth x hx t ht htx
  replace b3 := b3 x hx hxϖ t ht htx
  have hE : (ϖ : X.E) * star (ϖ : X.E) = p := by
    have := congrArg (fun r : 𝓞 X.E => (r : X.E)) hϖ
    simp only [map_mul, map_natCast, RingOfIntegers.coe_eq_algebraMap] at this
    exact this
  have hpE : (p : X.E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hϖ0 : (ϖ : X.E) ≠ 0 := left_ne_zero_of_mul (hE ▸ hpE)
  have hϖ1 : star (ϖ : X.E) ≠ 0 := right_ne_zero_of_mul (hE ▸ hpE)
  have hO : ∀ y ∈ per A N N', (ϖ : X.E) • y ∈ per A N N' := fun y hy => (per A N N').smul_mem ϖ hy
  have hO' : ∀ y ∈ per A N N', star (ϖ : X.E) • y ∈ per A N N' := fun y hy => (per A N N').smul_mem (X.conjO ϖ) hy
  have hfin : ∀ k : ℕ, k ≠ 0 → (scl (k : X.E) (per A N N').toAddSubgroup).relIndex (per A N N').toAddSubgroup ≠ 0 :=
    fun k hk => by
      have := hfin0 (k : 𝓞 X.E) (Nat.cast_ne_zero.2 hk)
      rwa [show ((k : 𝓞 X.E) : X.E) = k by simp] at this
  have hSup : ∀ (k : ℕ), Nat.Coprime k p → ∀ y, (k : X.E) • (y - t) ∈
      scl ((ϖ : X.E) / star (ϖ : X.E)) (per A N N').toAddSubgroup → y - x ∈ mulLat p (homAt (divs ϖ) N N') := by
    intro k hk y hy
    rw [← sub_add_sub_cancel y t x]
    refine add_mem (b5 _ k hk hy) ?_
    obtain ⟨w, hw, hw'⟩ := htx
    refine ⟨(g : 𝓞 X.E) • w, Submodule.smul_mem _ _ fun P hP => hw P ((hS P).2 (Or.inl ?_)), ?_⟩
    · exact (mem_divs (by rintro rfl; exact hϖ0 (by simp)) P).1 hP
    · rw [← hw']
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_mul, mul_smul]
  have hfixW : ∀ l ∈ per A N N', Wx A l (A.e a b N N') = A.e a b N N' := fun l hl =>
    funext fun z => hfix _ ⟨l, hl, rfl⟩ z
  replace hP := hP N N' hN hN'
  replace hsm := hsm N N' hN hN'
  set u : X.E := (ϖ : X.E) / star (ϖ : X.E) with hu
  set e := A.e a b N N'
  set Θ := A.thInd S N N' (p * g) x
  set M : AddSubgroup (HomE X.E a b) := (per A N N').toAddSubgroup with hM
  set B : AddSubgroup (HomE X.E a b) := (halfBO S (per A N N') (p * g)).toAddSubgroup with hB
  change ∀ y ∈ M, _ ∈ M at hO hO'
  change ∀ y ∈ M, _ ∈ B at b1
  change ∀ y ∈ B, _ ∈ M at b2
  change _ ∈ M at b3
  change ∀ x ∈ B, ∀ y ∈ B, _ at b6
  change ∀ x, x ∈ M ↔ ∀ y ∈ M, _ at hsd
  change ∀ x, ∃ n : ℕ, 0 < n ∧ _ ∈ M at hfull
  have huu : u * star u = 1 := by rw [hu, star_div₀, star_star]; field_simp
  have hpu : ∀ y ∈ M, (p : X.E) • u • y ∈ M := fun y hy => by
    have := hO _ (hO y hy)
    rwa [smul_smul, show (ϖ : X.E) * ϖ = p * u by rw [← hE, hu]; field_simp, mul_smul] at this
  have hpu' : ∀ y ∈ M, (p : X.E) • y = u • star (ϖ : X.E) • star (ϖ : X.E) • y := fun y _ => by
    rw [smul_smul, smul_smul, ← hE, hu]; congr 1; field_simp
  have hBM : ∀ y ∈ B, ((p * g : ℕ) : X.E) • y ∈ M := fun y hy => by
    have := hO _ (hO _ (b2 y hy))
    rw [smul_smul, smul_smul] at this
    convert this using 2
    push_cast; rw [← hE]; field_simp
  have hMB : ∀ y ∈ M, ((p * g : ℕ) : X.E) • y ∈ B := fun y hy => by
    have := b1 _ (hO' _ (hO' y hy))
    rwa [mul_smul, ← hpu' y hy, smul_smul, mul_comm, ← Nat.cast_mul] at this
  have hq : ∀ y s : HomE X.E a b, brkE A y s ∈ TaylorLogMetric.Qbar := fun y s => by
    obtain ⟨r, hr⟩ := rat_of_biadd (E := X.E) (imH A) (fun x y z => (h4 x y z).2.2.1) (fun x y z => (h4 x y z).2.2.2) M
      (fun x hx => (hsd x).1 hx) hfull s y
    rw [h5, hr]; exact (hroot r).1
  have hζ : ∀ y s : HomE X.E a b, Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (coc A s y : ℂ)) ∈ TaylorLogMetric.Qbar ∧
      ‖TaylorLogMetric.lamC lam (Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (coc A s y : ℂ)))‖ = 1 := fun y s => by
    obtain ⟨r, hr⟩ := rat_of_biadd (E := X.E) (coc A) (fun x y z => (h4 x y z).1) (fun x y z => (h4 x y z).2.1) B b6
      (fun x => by
        obtain ⟨k, hk, hx⟩ := hfull x
        exact ⟨p * g * k, Nat.mul_pos hpg0 hk, by rw [Nat.cast_mul, mul_smul]; exact hMB _ hx⟩) s y
    rw [hr]; exact hroot r
  have hpgE : ((p * g : ℕ) : X.E) ≠ 0 := Nat.cast_ne_zero.2 hpg0.ne'
  have hfB : M.relIndex B ≠ 0 := relIndex_ne_zero_of_smul hpgE (hfin _ hpg0.ne') hBM
  have hB₂ : scl (p : X.E) B ≤ B := by
    rintro _ ⟨y, hy, rfl⟩
    exact nat_smul_mem (E := X.E) B p hy
  obtain ⟨R, hR⟩ := r1 M B hfB
  obtain ⟨R₂, hR₂⟩ := r1 M (scl (p : X.E) B) fun h => hfB (AddSubgroup.relIndex_eq_zero_of_le_right hB₂ h)
  have hg₂ : ∀ y ∈ scl (p : X.E) B, (g : X.E) • y ∈ M := by
    rintro _ ⟨y, hy, rfl⟩
    have := hBM y hy
    rwa [mul_comm, Nat.cast_mul, mul_smul] at this
  have hcg : Nat.Coprime (cA * g) p := Nat.Coprime.mul_left hcA hg
  have hP' := fun y (hy : y ∈ R₂) => hP (y - t) ⟨cA * g, hcg, by
    rw [smul_sub]
    refine M.sub_mem ?_ b3
    rw [Nat.cast_mul, mul_smul]
    exact nat_smul_mem M cA (hg₂ y (hR₂.1 y hy))⟩
  choose! N₀ hN₀ halg hclo using hP'
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = cA * g * ∏ y ∈ R₂, N₀ y := ⟨_, rfl⟩
  have hN₁p : Nat.Coprime N₁ p := hN₁ ▸ Nat.Coprime.mul_left hcg (Nat.Coprime.prod_left hN₀)
  have hdv : ∀ y ∈ R₂, N₀ y ∣ N₁ := fun y hy => hN₁ ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hy) _
  have hN₁t : (N₁ : X.E) • t ∈ M := by
    rw [hN₁, mul_comm, Nat.cast_mul, mul_smul]
    exact nat_smul_mem M _ b3
  have hB₁ : scl ((N₁ : X.E) * u) M ≤ B := by
    rintro _ ⟨y, hy, rfl⟩
    have := b1 _ (nat_smul_mem (E := X.E) M (cA * ∏ y ∈ R₂, N₀ y) hy)
    rw [smul_smul] at this
    change ((N₁ : X.E) * u) • y ∈ B
    convert this using 2
    rw [hN₁]; push_cast; ring
  obtain ⟨R₁, hR₁⟩ := r1 M (scl ((N₁ : X.E) * u) M) fun h => hfB (AddSubgroup.relIndex_eq_zero_of_le_right hB₁ h)
  have hpK : ∀ y ∈ scl u M, (p : X.E) • y ∈ M := by
    rintro _ ⟨y, hy, rfl⟩
    exact hpu y hy
  have hMK : ∀ y ∈ M, (p : X.E) • y ∈ scl u M := fun y hy => ⟨_, hO' _ (hO' y hy), (hpu' y hy).symm⟩

  have hcard : R₁.card = (scl u M).relIndex M := by
    rw [r2 _ _ _ hR₁, ← scl_scl, relIndex_scl_nat M _ hN₁p hpK]
    refine GlobalTheory.T.relIndex_eq_of_selfDual_alternating _ (imH A) M (scl u M) (fun x y z => (h4 x y z).2.2.1) (fun x y => by rw [h3, h3]; ring) hsd
      (fun x => ?_) (relIndex_ne_zero_of_smul hpE (hfin _ hp.ne_zero) hpK)
      (fun h => hfin _ hp.ne_zero (AddSubgroup.relIndex_eq_zero_of_le_left ?_ h))
    · have e1 : ∀ y, imH A x (u • y) = imH A (star u • x) y := fun y => by rw [hadj, star_star]
      constructor
      · rintro ⟨m, hm, rfl⟩ _ ⟨y, hy, rfl⟩
        change ∃ n : ℤ, imH A (u • m) (u • y) = n
        rw [hadj, smul_smul, mul_comm, huu, one_smul]
        exact (hsd m).1 hm y hy
      · intro h
        refine ⟨star u • x, (hsd _).2 fun y hy => ?_, ?_⟩
        · rw [← e1]; exact h _ ⟨y, hy, rfl⟩
        · change u • star u • x = x
          rw [smul_smul, huu, one_smul]
    · rintro _ ⟨y, hy, rfl⟩
      exact hMK y hy
  obtain ⟨c, hc, hcd⟩ := relIndex_dvd (E := X.E) M B (scl u M) hp hg (by
      rintro _ ⟨y, hy, rfl⟩
      have := b1 y hy
      rwa [mul_smul] at this)
    (fun h => hfin _ hpg0.ne' (AddSubgroup.relIndex_eq_zero_of_le_left (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hMB y hy, ?_⟩
      have := hMK _ (nat_smul_mem (E := X.E) M g hy)
      rwa [smul_smul, ← Nat.cast_mul] at this) h))
  have hnorm := norm_lamC_ratio lam hn0 hc (hcard ▸ hnd.trans hcd)
  have hnq : (n : ℂ)⁻¹ ∈ TaylorLogMetric.Qbar := inv_mem (natCast_mem _ n)

  have hsum := r3 _ M B _ _ R R₁ R₂ (fun y => Wx A (-t) (Wx A y e)) hB₁ hB₂ (fun y hy => by
      obtain ⟨s, s', hs⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.mul_left hN₁p hg)
      refine ⟨_, ⟨_, zsmul_mem (b2 y hy) s, rfl⟩, _, ⟨_, zsmul_mem hy s', rfl⟩, ?_⟩
      have hs' : (s : X.E) * (N₁ * g) + s' * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → X.E) hs
      simp only [DistribSMul.toAddMonoidHom_apply, ← Int.cast_smul_eq_zsmul X.E, smul_smul, ← add_smul]
      rw [show (N₁ : X.E) * u * (s * (g * (star (ϖ : X.E) / ϖ))) + p * s' = 1 by rw [← hs', hu]; field_simp, one_smul, sub_self]
      exact zero_mem _)
    (fun y₁ h₁ y₂ h₂ h => by
      refine mem_of_coprime (E := X.E) M hg ?_ ?_
      · have := sub_mem (nat_smul_mem (E := X.E) M g h) (hg₂ y₂ h₂)
        rwa [smul_add, add_sub_cancel_right] at this
      · obtain ⟨m, hm, rfl⟩ := mem_scl.1 h₁
        rw [mul_smul, smul_comm]
        exact nat_smul_mem M _ (hpu m hm))
    hR hR₁ hR₂ (fun y hy l hl hl' => by
      rw [← Wx_Wx_of_int A (b6 y hy l hl'), hfixW l hl])
  set γ : HomE X.E a b → ℂ := fun y => (n : ℂ)⁻¹ * Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (coc A (-t) y : ℂ)) with hγ
  have hγq : ∀ y, γ y ∈ TaylorLogMetric.Qbar := fun y => mul_mem hnq (hζ y _).1
  have hΘ : Θ = fun z => ∑ q ∈ R₂ ×ˢ R₁, (γ q.1 * brkE A q.2 (-t)) * Wx A q.2 (Wx A (q.1 - t) e) z := by
    rw [hth R hR, Wx_sum]
    funext z
    have := congrFun hsum z
    simp only [Finset.sum_apply] at this
    beta_reduce
    rw [this, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ h₂ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ h₁ => ?_
    rw [Wx_neg_add A t (b6 _ (hB₁ (hR₁.1 _ h₁)) _ (hB₂ (hR₂.1 _ h₂))), hγ]
    ring
  have hjet : ∀ m, jetC A.cD Θ m =
      ∑ q ∈ R₂ ×ˢ R₁, (γ q.1 * brkE A q.2 (-t)) * jetC A.cD (Wx A q.2 (Wx A (q.1 - t) e)) m := fun m => by
    rw [hΘ]
    exact h8 _ (R₂ ×ˢ R₁) (fun q => γ q.1 * brkE A q.2 (-t)) (fun q => Wx A q.2 (Wx A (q.1 - t) e))
      (fun q _ => h7 q.2 _ (h7 (q.1 - t) e hsm)) m
  have halg' : ∀ q ∈ R₂ ×ˢ R₁, ∀ m, jetC A.cD (Wx A q.2 (Wx A (q.1 - t) e)) m ∈ TaylorLogMetric.Qbar := by
    rintro ⟨y₂, y₁⟩ hq' m
    obtain ⟨h₂, h₁⟩ := Finset.mem_product.1 hq'
    obtain ⟨z, hz, rfl⟩ := mem_scl.1 (hR₁.1 _ h₁)
    obtain ⟨k, hk⟩ := hdv y₂ h₂
    have := halg y₂ h₂ _ (nat_smul_mem (E := X.E) M k hz) m
    rw [smul_smul] at this
    rwa [show (N₁ : X.E) * u = N₀ y₂ * u * k by rw [hk]; push_cast; ring]
  refine ⟨fun m => hjet m ▸ sum_mem fun q hq' => mul_mem (mul_mem (hγq _) (hq _ _)) (halg' q hq' m), ?_⟩
  refine clo_congr (clo_sum R₂ _ fun y₂ h₂ => clo_class A lam M hsd hadj hq huu hpu hN₁p (hdv y₂ h₂) hR₁ hN₁t (ptTab ι un)
    (fun y m => TaylorLogMetric.lamC lam (jetC A.cD (Wx A y (Wx A (y₂ - t) e)) m)) (hclo y₂ h₂) (hγq y₂) ?_ _ (hSup N₁ hN₁p))
    subset_rfl subset_rfl fun m _ => ?_
  · rw [hγ, mul_right_comm, lamC_mul lam (mul_mem hnq (natCast_mem _ _)) (hζ _ _).1, norm_mul, (hζ _ _).2, mul_one]
    exact hnorm
  · rw [hjet, lamC_sum _ _ _ fun q hq' => mul_mem (mul_mem (hγq _) (hq _ _)) (halg' q hq' m), Finset.sum_product]
    refine Finset.sum_congr rfl fun y₂ h₂ => Finset.sum_congr rfl fun y₁ h₁ => ?_
    exact lamC_mul lam (mul_mem (hγq _) (hq _ _)) (halg' _ (Finset.mk_mem_product h₂ h₁) m)
end GlobalTheory.MomT.CosetBar
