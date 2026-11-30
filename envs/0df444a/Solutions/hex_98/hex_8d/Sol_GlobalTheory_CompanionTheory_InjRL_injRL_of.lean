-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InjRL.injRL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:03.531406+00:00
-- url     : https://prove2.me/submissions/e124b05d-7c6d-4d33-aae8-45f6474a4e67

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_e3.hex_de.Thm_GlobalTheory_CompanionTheory_InjRL_degL_bdL
import Theorems.hex_23.hex_96.Thm_GlobalTheory_CompanionTheory_InjRL_partL_bdK
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_CompanionTheory_InjRL_suppL_bdL
import Theorems.hex_18.hex_17.Thm_GlobalTheory_CompanionTheory_InjRL_pot_lt
import Theorems.hex_83.hex_cb.Thm_GlobalTheory_CompanionTheory_InjRL_ftL_bdL
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_CompanionTheory_InjRL_wtL_omN
import Theorems.hex_f4.hex_c6.Thm_GlobalTheory_CompanionTheory_InjRL_wtProjL
import Theorems.hex_70.hex_c2.Thm_GlobalTheory_CompanionTheory_InjRL_inRR_closed
import Theorems.hex_ea.hex_b9.Thm_GlobalTheory_CompanionTheory_InjRL_suppL_sub
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_InjRL_suppL_sum
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
namespace GlobalTheory.CompanionTheory.InjRL
theorem _root_.solution (hB : BdSqL) (hV : VanKL) : InjRL := by
  intro n lam hanti lev hlev V _ _ E1 E2 hA u y hu hS hD hb
  have hP : IsPairA E1 E2 := ⟨hA.gl1, hA.gl2, hA.comm⟩
  have hcl : ∀ l m k : Lt n, inRR lev l → inRR lev m → l.2.1.2 = m.2.1.1 → k.1 = xor l.1 m.1 →
      k.2.1 = (l.2.1.1, m.2.1.2) → inRR lev k := inRR_closed hlev.1
  set τ : Fin n → ℝ := muQ lam lev + (2 : ℝ) • rhoV n with hτ
  have hsq : ∀ x, bdL (inRR lev) E1 E2 (bdL (inRR lev) E1 E2 x) = 0 := fun x =>
    LinearMap.congr_fun (hB n _ hcl V E1 E2 hP) x
  have main : ∀ N (y : Cq n V), (∀ A, y A ≠ 0 → A.card = (omN n).card + 1 ∧ potL (pPart A) < N) →
      SuppL (inRR lev) y → WtL E1 E2 τ y → bdL (inRR lev) E1 E2 y = Pi.single (omN n) u → u = 0 := by
    intro N
    induction N with
    | zero =>
      intro y h _ _ hb
      obtain rfl : y = 0 := funext fun A => by by_contra h'; exact Nat.not_lt_zero _ (h A h').2
      simpa using (congrFun hb (omN n)).symm
    | succ N ih =>
      intro y h hys hw hb
      let r : Finset (Lt n) → Cq n V := fun B A => if pPart A = B then y A else 0
      have hry : ∀ B A, r B A ≠ 0 → pPart A = B ∧ y A ≠ 0 := fun B A hA => by
        simp only [r] at hA
        split_ifs at hA with h1
        · exact ⟨h1, hA⟩
        · exact absurd rfl hA
      have hr : ∀ B, PartL B (r B) := fun B A hA => (hry B A hA).1
      have hrD : ∀ B, DegL ((omN n).card + 1) (r B) := fun B A hA => (h A (hry B A hA).2).1
      have hsum : y = ∑ B, r B := funext fun A => by simp [r, Finset.sum_apply]
      have hrne : ∀ B A, r B A ≠ 0 → potL B < N + 1 ∧ B.Nonempty ∧ ∀ l ∈ B, l.1 = true ∧ inUU lev l := fun B A hA => by
        obtain ⟨h3, h2⟩ := hry B A hA
        have h4 := h A h2
        refine ⟨h3 ▸ h4.2, nonempty_iff_ne_empty.2 fun hB => ?_, fun l hl => ?_⟩
        · have hsub : A ⊆ omN n := fun i hi => mem_filter.2 ⟨mem_univ _, by
            by_contra hc
            have : i ∈ pPart A := mem_filter.2 ⟨hi, by simpa using hc⟩
            rw [h3, hB] at this
            exact notMem_empty i this⟩
          have := card_le_card hsub
          omega
        · rw [← h3] at hl
          obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
          refine ⟨hl2, (hys A h2 l hl1).resolve_left ?_⟩
          rw [hl2]; simp
      have hrw : ∀ B, WtL E1 E2 τ (r B) := fun B c => funext fun A => by
        have := congrFun (hw c) A
        change kA E1 E2 c c (y A) + (wtL A c : ℂ) • y A = (τ c : ℂ) • y A at this
        change kA E1 E2 c c (r B A) + (wtL A c : ℂ) • r B A = (τ c : ℂ) • r B A
        simp only [r]
        split_ifs
        · exact this
        · simp
      have hz : ∀ B, potL B = N → bdL isK E1 E2 (r B) = 0 := by
        intro B hBN
        funext A
        by_contra hne
        have hAB : pPart A = B := partL_bdK E1 E2 (hr B) A hne
        have hr0 : r B ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
        obtain ⟨A₀, hA₀⟩ := Function.ne_iff.1 hr0
        obtain ⟨-, hBn, -⟩ := hrne B A₀ hA₀
        have hAo : A ≠ omN n := by
          rintro rfl
          obtain ⟨i, hi⟩ := hBn
          rw [← hAB] at hi
          have h1 := (mem_filter.1 hi).2
          have h2 := (mem_filter.1 (mem_filter.1 hi).1).2
          rw [h1] at h2
          simp at h2
        have e := congrFun hb A
        rw [Pi.single_eq_of_ne hAo, hsum, map_sum, Finset.sum_apply, Finset.sum_eq_single B] at e
        · apply hne
          by_contra h'
          have := pot_lt lev E1 E2 (hr B) A (by rw [Pi.sub_apply, e, zero_sub]; exact neg_ne_zero.2 h')
          rw [hAB] at this
          exact lt_irrefl _ this
        · intro B' _ hB'
          by_cases h1 : r B' = 0
          · simp [h1]
          obtain ⟨A₁, hA₁⟩ := Function.ne_iff.1 h1
          have h2 := (hrne B' A₁ hA₁).1
          have h3 : bdL isK E1 E2 (r B') A = 0 := by
            by_contra h3; exact hB' ((partL_bdK E1 E2 (hr B') A h3).symm.trans hAB)
          by_contra h4
          have := pot_lt lev E1 E2 (hr B') A (by rw [Pi.sub_apply, h3, sub_zero]; exact h4)
          rw [hAB] at this
          omega
        · simp
      have hex : ∀ B, ∃ t : Cq n V, WtL E1 E2 τ t ∧ (potL B = N → bdL isK E1 E2 t = r B) ∧ (potL B ≠ N → t = 0) ∧
          (t = 0 ∨ PartL B t) ∧ DegL ((omN n).card + 1 + 1) t ∧ SuppL (inRR lev) t := by
        intro B
        by_cases h0 : potL B = N ∧ r B ≠ 0
        · obtain ⟨A₀, hA₀⟩ := Function.ne_iff.1 h0.2
          obtain ⟨-, hBn, hBU⟩ := hrne B A₀ hA₀
          obtain ⟨t, t1, t2, t3, t4⟩ := hV n lam hanti lev hlev V E1 E2 hA B _ (r B) hBn hBU (hr B) (hrD B) (hrw B)
            (hz B h0.1)
          refine ⟨t, t3, fun _ => t4, fun h => absurd h0.1 h, Or.inr t1, t2, fun A hA i hi => ?_⟩
          by_cases hci : i.1 = false
          · exact Or.inl hci
          · have : i ∈ pPart A := mem_filter.2 ⟨hi, by simpa using hci⟩
            have e : pPart A = B := t1 A hA
            rw [e] at this
            exact Or.inr (hBU i this).2
        · refine ⟨0, fun c => by simp, fun h => ?_, fun _ => rfl, Or.inl rfl, fun A hA => absurd rfl hA,
            fun A hA => absurd rfl hA⟩
          rw [map_zero]
          by_contra h'
          exact h0 ⟨h, Ne.symm h'⟩
      choose t t1 t2 t3 t4 t5d t5 using hex
      refine ih (y - ∑ B, bdL (inRR lev) E1 E2 (t B)) (fun A hA => ?_)
        (suppL_sub hys (suppL_sum _ _ fun B _ => suppL_bdL hcl E1 E2 (t5 B))) (fun c => ?_) ?_
      · have e : (y - ∑ B, bdL (inRR lev) E1 E2 (t B)) A =
            ∑ B, ((if potL B = N then 0 else r B A) - (bdL (inRR lev) E1 E2 (t B) - bdL isK E1 E2 (t B)) A) := by
          rw [Pi.sub_apply, congrFun hsum A, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs with h1
          · rw [Pi.sub_apply, t2 B h1]; abel
          · simp [t3 B h1]
        rw [e] at hA
        obtain ⟨B, -, hB⟩ := exists_ne_zero_of_sum_ne_zero hA
        by_cases h1 : potL B = N
        · rw [if_pos h1, zero_sub, neg_ne_zero] at hB
          rcases t4 B with h2 | h2
          · simp [h2] at hB
          · have h3 := pot_lt lev E1 E2 h2 A hB
            refine ⟨?_, by omega⟩
            rw [Pi.sub_apply] at hB
            by_cases h4 : bdL (inRR lev) E1 E2 (t B) A = 0
            · refine degL_bdL isK E1 E2 (t5d B) A fun h5 => hB (by rw [h4, h5, sub_zero])
            · exact degL_bdL _ E1 E2 (t5d B) A h4
        · rw [if_neg h1, t3 B h1] at hB
          have hB' : r B A ≠ 0 := by simpa using hB
          have h2 := (hrne B A hB').1
          have h3 := (hry B A hB')
          exact ⟨(h A h3.2).1, by rw [h3.1]; omega⟩
      · rw [map_sub, map_sum, hw c, smul_sub, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Module.End.mul_apply, (ftL_bdL hP _ c).eq, Module.End.mul_apply, t1 B c, map_smul]
      · rw [map_sub, map_sum, hb, Finset.sum_eq_zero, sub_zero]
        exact fun B _ => hsq _
  obtain ⟨y', y1, y2, y3⟩ := wtProjL hP (fun c x y => hA.unitK c c x y)
    (fun x => by
      obtain ⟨S, h1, h2, h3⟩ := hA.locFin x
      exact ⟨S, h1, h2, fun c => h3 c c⟩) _ (fun c => ftL_bdL hP _ c) τ y (fun c => funext fun A => by
    rw [hb]
    change kA E1 E2 c c ((Pi.single (omN n) u : Cq n V) A) + (wtL A c : ℂ) • (Pi.single (omN n) u : Cq n V) A =
      (τ c : ℂ) • (Pi.single (omN n) u : Cq n V) A
    by_cases e : A = omN n
    · subst e
      have h1 : kA E1 E2 c c u = (muQ lam lev c : ℂ) • u := hu.1 c
      rw [Pi.single_eq_same, h1, wtL_omN, ← add_smul, hτ]
      simp
    · simp [Pi.single_eq_of_ne e])
  refine main ((univ.sup fun A : Finset (Lt n) => potL A) + 1) y' (fun A hA => ⟨hD A fun h => hA (y3 A h), ?_⟩)
    (fun A hA => hS A fun h => hA (y3 A h)) y1 (y2.trans hb)
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun A : Finset (Lt n) => potL A) (mem_univ _))
end GlobalTheory.CompanionTheory.InjRL
