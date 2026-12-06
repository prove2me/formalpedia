-- Prove2me | solution 1 for GlobalTheory.MomT.HalfIncl.half_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:09.201998+00:00
-- url     : https://prove2.me/submissions/299f604a-0e62-4da1-8354-07dfbca96f2b

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_MomT_HalfIncl_mem_of_loc
import Theorems.hex_60.hex_94.Thm_GlobalTheory_MomT_HalfIncl_loc_self
import Theorems.hex_25.hex_1c.Thm_GlobalTheory_MomT_HalfIncl_loc_smul
import Theorems.hex_b8.hex_11.Thm_P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde
import Theorems.hex_4a.hex_6f.Thm_GlobalTheory_MomT_HalfIncl_mem_twO
import Theorems.hex_1f.hex_82.Thm_GlobalTheory_MomT_HalfIncl_mem_mulLat
import Theorems.hex_c4.hex_d7.Thm_GlobalTheory_MomT_HalfIncl_nat_notMem
import Theorems.hex_02.hex_c1.Thm_GlobalTheory_MomT_HalfIncl_exists_prime_over
import Theorems.hex_df.hex_50.Thm_GlobalTheory_MomT_HalfIncl_expS_conj
import Theorems.hex_4e.hex_53.Thm_GlobalTheory_MomT_HalfIncl_expS_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
import Theorems.hex_9c.hex_bf.Thm_GlobalTheory_MomT_CocInt_cocycle_integral
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_MomT_mem_smulLat
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff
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
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.HalfIncl
namespace GlobalTheory.MomT.HalfIncl
theorem _root_.solution : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S SG : Finset (HeightOneSpectrum (𝓞 X.E))) (ϖ : 𝓞 X.E) (p g cA : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), Ctx A a b S SG ϖ p g cA → IsSdLat N → IsSdLat N' → A.AA ≠ ⊥ ∧ (∀ y ∈ per A N N', ((g : X.E) * ((ϖ : X.E) / star (ϖ : X.E))) • y ∈ halfBO S (per A N N') (p * g)) ∧ (∀ y ∈ halfBO S (per A N N') (p * g), ((g : X.E) * (star (ϖ : X.E) / (ϖ : X.E))) • y ∈ per A N N') ∧ (∀ x ∈ divLat cA (homAt S N N'), x ∈ homAt (divs ϖ) N N' → ∀ t ∈ halfAO S (per A N N') (cA * (p * g)), t - x ∈ mulLat (p * g) (homAt S N N') → ((cA * g : ℕ) : X.E) • t ∈ per A N N') ∧ (∀ y ∈ per A N N', y ∈ homAt S N N' ∧ (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ halfAO S (per A N N') (cA * (p * g)) ∧ (((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ mulLat (p * g) (homAt SG N N') ∧ ((((cA * g : ℕ) : X.E) * star (ϖ : X.E)) • y ∈ mulLat (p * g) (homAt S N N') ↔ y ∈ smulLat (ϖ : X.E) (per A N N'))) ∧ (∀ (y : HomE X.E a b) (n : ℕ), Nat.Coprime n p → (n : X.E) • y ∈ smulLat ((ϖ : X.E) / star (ϖ : X.E)) (per A N N') → y ∈ mulLat p (homAt (divs ϖ) N N')) ∧ (∀ x ∈ halfBO S (per A N N') (p * g), ∀ y ∈ halfBO S (per A N N') (p * g), ∃ n : ℤ, coc A x y = n) ∧ ∀ x ∈ halfAO S (per A N N') (cA * (p * g)), ∀ y ∈ halfAO S (per A N N') (cA * (p * g)), ∃ n : ℤ, coc A x y = n := by
  intro X A a b S SG ϖ p g cA N N' hC hN hN'
  obtain ⟨hX, ⟨hδ, -, hSc, hAS, hfg, hLa⟩, hAc, -, hp, hϖ, hcop, hS, hSG, hg, hcA⟩ := hC
  have hp0 : p ≠ 0 := hp.ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; exact hp.one_lt.ne' (by simpa using hg)
  have hcA0 : cA ≠ 0 := by rintro rfl; exact hp.one_lt.ne' (by simpa using hcA)
  have hpE : (p : X.E) ≠ 0 := by exact_mod_cast hp0
  have hgE : (g : X.E) ≠ 0 := by exact_mod_cast hg0
  have hcE : (cA : X.E) ≠ 0 := by exact_mod_cast hcA0
  have hpO : (p : 𝓞 X.E) ≠ 0 := by exact_mod_cast hp0
  have hϖO : ϖ ≠ 0 := left_ne_zero_of_mul (hϖ ▸ hpO)
  obtain ⟨w, hw⟩ : ∃ w, w = X.conjO ϖ := ⟨_, rfl⟩
  have hstar : star (ϖ : X.E) = (w : X.E) := by rw [hw]; rfl
  have hconj : ∀ Q : HeightOneSpectrum (𝓞 X.E), w ∈ Q.asIdeal → conjPrime₂ Q ∈ S := fun Q h =>
    (hS _).2 (Or.inl (by rw [hw] at h; exact h))
  rw [← hw] at hϖ hcop hAc
  have hwO : w ≠ 0 := right_ne_zero_of_mul (hϖ ▸ hpO)
  have hpE' : (p : X.E) = (ϖ : X.E) * (w : X.E) := by
    have := congrArg (algebraMap (𝓞 X.E) X.E) hϖ
    rw [map_mul, map_natCast] at this
    exact this.symm
  have hϖE : (ϖ : X.E) ≠ 0 := left_ne_zero_of_mul (hpE' ▸ hpE)
  have hwE : (w : X.E) ≠ 0 := right_ne_zero_of_mul (hpE' ▸ hpE)
  have hSw : ∀ Q ∈ S, w ∉ Q.asIdeal := fun Q hQ h => hSc Q hQ (hconj Q h)
  have hnS : ∀ Q : HeightOneSpectrum (𝓞 X.E), Q ∉ S → ϖ ∉ Q.asIdeal := fun Q hQ h => hQ ((hS Q).2 (Or.inl h))
  have hpm : ∀ Q : HeightOneSpectrum (𝓞 X.E), ϖ ∈ Q.asIdeal → (p : 𝓞 X.E) ∈ Q.asIdeal := fun Q h =>
    hϖ ▸ Q.asIdeal.mul_mem_right _ h
  have hone : ∀ Q : HeightOneSpectrum (𝓞 X.E), (1 : 𝓞 X.E) ∉ Q.asIdeal := fun Q => Q.asIdeal.primeCompl.one_mem
  have hmul : ∀ (Q : HeightOneSpectrum (𝓞 X.E)) {s t : 𝓞 X.E}, s ∉ Q.asIdeal → t ∉ Q.asIdeal → s * t ∉ Q.asIdeal :=
    fun Q _ _ hs ht => Q.asIdeal.primeCompl.mul_mem hs ht
  have hAA : A.AA ≠ ⊥ := by
    obtain ⟨Q, hQ⟩ := exists_prime_over (E := X.E) hp
    have h1 : localization₂ Q.asIdeal A.AA = localization₂ Q.asIdeal 1 := by
      rcases Q.isPrime.mem_or_mem (hϖ ▸ hQ) with h | h
      · exact hAS Q ((hS Q).2 (Or.inl h))
      · exact hAc Q ((mem_divs hwO Q).2 h)
    intro h0
    have h2 : (1 : X.E) ∈ localization₂ Q.asIdeal A.AA := h1 ▸ loc_self Q (Submodule.mem_one.2 ⟨1, map_one _⟩)
    obtain ⟨s, hs, h3⟩ := h2
    rw [h0, Submodule.mem_bot, Algebra.smul_def, mul_one, RingOfIntegers.coe_eq_zero_iff] at h3
    exact hs (h3 ▸ Q.asIdeal.zero_mem)
  have hloc := fun P hP => (GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hfg hAA hN hN').2.2.2 P (hAS P hP)
  have hhom : ∀ T : Finset (HeightOneSpectrum (𝓞 X.E)), (∀ P ∈ T, P ∈ S) → ∀ y : HomE X.E a b,
      y ∈ homAt T N N' ↔ ∀ P ∈ T, y ∈ localization₂ P.asIdeal (per A N N') := fun T hT y =>
    forall₂_congr fun P hP => (hloc P (hT P hP) y).symm
  have hhS := hhom S fun _ h => h
  have hhG := hhom SG fun P h => (hS P).2 (Or.inr h)
  have hhD := hhom (divs ϖ) fun P h => (hS P).2 (Or.inl ((mem_divs hϖO P).1 h))
  have hcoc := (GlobalTheory.MomT.CocInt.cocycle_integral X A a b N N' hX hδ (hLa N N' hN hN').2).2.2
  have hpg : p * g ≠ 0 := mul_ne_zero hp0 hg0
  simp only [hstar]
  refine ⟨hAA, fun y hy => ?_, fun y hy => ?_, fun x _ hx t ht htx => ?_, fun y hy => ⟨?_, ?_, ?_, ?_⟩,
    fun y n hn hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    rw [smul_smul]
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e]
    · refine loc_smul' (loc_self Q hy) 1 (w * w) (hmul Q (hSw Q h1) (hSw Q h1)) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul' (loc_self Q hy) (g * g * ϖ * ϖ) 1 (hone Q) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul' (loc_self Q hy) (g * ϖ) w (fun h => h2 (hconj Q h)) ?_
      push_cast; field_simp
  · refine mem_of_loc fun Q => ?_
    have h := (mem_twO _ _ _ _).1 hy Q
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e] at h
    · refine loc_smul h (g * g * w * w) 1 (hone Q) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul h 1 (ϖ * ϖ) (hmul Q (hnS Q h1) (hnS Q h1)) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul h (g * w) ϖ (hnS Q h1) ?_
      push_cast; field_simp
  · refine mem_of_loc fun Q => ?_
    have h := (mem_twO _ _ _ _).1 ht Q
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> simp only [e, neg_zero, neg_neg] at h
    · by_cases hQ : ϖ ∈ Q.asIdeal
      · have h3 := (hhD x).1 hx Q ((mem_divs hϖO Q).2 hQ)
        have h4 := (hhS _).1 ((mem_mulLat _ hpg _).1 htx) Q h1
        have h5 : (1 : X.E) • (t - x) ∈ localization₂ Q.asIdeal (per A N N') := by
          refine loc_smul h4 (p * g) 1 (hone Q) ?_
          push_cast; field_simp
        rw [one_smul] at h5
        have h6 := add_mem h3 h5
        rw [add_sub_cancel] at h6
        refine loc_smul' h6 (cA * g) 1 (hone Q) ?_
        push_cast; field_simp
      · refine loc_smul h 1 p (hSG Q (((hS Q).1 h1).resolve_left hQ)) ?_
        push_cast; field_simp
    · refine loc_smul h (cA * g * (cA * (p * g))) 1 (hone Q) ?_
      push_cast; field_simp
    · refine loc_smul h (cA * g) 1 (hone Q) ?_
      push_cast; field_simp
  · exact (hhS y).2 fun P _ => loc_self P hy
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    rw [smul_smul]
    rcases expS_cases S Q with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> simp only [e, neg_zero, neg_neg]
    · refine loc_smul' (loc_self Q hy) (cA * (p * g) * (cA * g * w)) 1 (hone Q) ?_
      push_cast; field_simp
    · refine loc_smul' (loc_self Q hy) 1 ϖ (hnS Q h1) ?_
      push_cast; simp only [hpE']; field_simp
    · refine loc_smul' (loc_self Q hy) (cA * g * w) 1 (hone Q) ?_
      push_cast; field_simp
  · refine (mem_mulLat _ hpg _).2 ((hhG _).2 fun P hP => ?_)
    rw [smul_smul]
    refine loc_smul' (loc_self P hy) cA ϖ (fun h => hSG P hP (hpm P h)) ?_
    push_cast; simp only [hpE']; field_simp
  · rw [mem_mulLat _ hpg, hhS, smul_smul, mem_smulLat]
    constructor
    · intro h
      refine ⟨(ϖ : X.E)⁻¹ • y, mem_of_loc fun Q => ?_, by rw [smul_smul, mul_inv_cancel₀ hϖE, one_smul]⟩
      by_cases hQ : ϖ ∈ Q.asIdeal
      · refine loc_smul (h Q ((hS Q).2 (Or.inl hQ))) 1 cA (nat_notMem hcA (hpm Q hQ)) ?_
        push_cast; simp only [hpE']; field_simp
      · refine loc_smul' (loc_self Q hy) 1 ϖ hQ ?_
        push_cast; field_simp
    · rintro ⟨m, hm, rfl⟩ P _
      rw [smul_smul]
      refine loc_smul' (loc_self P hm) cA 1 (hone P) ?_
      push_cast; simp only [hpE']; field_simp
  · obtain ⟨m, hm, e⟩ := hy
    have hn0 : (n : X.E) ≠ 0 := by
      have : n ≠ 0 := by rintro rfl; exact hp.one_lt.ne' (by simpa using hn)
      exact_mod_cast this
    have e' : y = ((n : X.E)⁻¹ * ((ϖ : X.E) / (w : X.E))) • m := by
      have e2 : ((ϖ : X.E) / (w : X.E)) • m = (n : X.E) • y := e
      rw [mul_smul, e2, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    refine (mem_mulLat _ hp0 _).2 ((hhD _).2 fun P hP => ?_)
    have hP' := (mem_divs hϖO P).1 hP
    have hw' := hSw P ((hS P).2 (Or.inl hP'))
    rw [e', smul_smul]
    refine loc_smul' (loc_self P hm) 1 (n * (w * w)) (hmul P (nat_notMem hn (hpm P hP')) (hmul P hw' hw')) ?_
    push_cast; simp only [hpE']; field_simp
  · refine hcoc x y fun Q => ⟨((p * g : ℕ) : X.E) ^ expS S Q, zpow_ne_zero _ (by exact_mod_cast hpg),
      (mem_twO _ _ _ _).1 hx Q, ?_⟩
    have h := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
    rwa [expS_conj hSc, zpow_neg, inv_inv, ← star_natCast (R := X.E), ← star_zpow₀] at h
  · refine hcoc x y fun Q => ⟨((cA * (p * g) : ℕ) : X.E) ^ (-expS S Q),
      zpow_ne_zero _ (by exact_mod_cast mul_ne_zero hcA0 hpg), (mem_twO _ _ _ _).1 hx Q, ?_⟩
    have h := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
    rwa [expS_conj hSc, zpow_neg, inv_inv, ← star_natCast (R := X.E), ← star_zpow₀] at h
end GlobalTheory.MomT.HalfIncl
