-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:32:24.272126+00:00
-- url     : https://prove2.me/submissions/05b26702-505a-4b40-97dd-6ba2a42351b9

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_5e.hex_9d.Thm_GlobalTheory_Count_PerpStep_hform_swap
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_Count_PerpStep_mem_perp
import Theorems.hex_bf.hex_fb.Thm_GlobalTheory_Count_PerpStep_sat_inf
import Theorems.hex_57.hex_ca.Thm_GlobalTheory_Count_PerpStep_perp_key
import Theorems.hex_6b.hex_9e.Thm_GlobalTheory_Count_PerpStep_ht_eq
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_Count_PerpStep_htQ_eq
import Theorems.hex_13.hex_58.Thm_GlobalTheory_Count_PerpStep_sat_mono
import Theorems.hex_5c.hex_b2.Thm_GlobalTheory_Count_PerpStep_rk_lt
import Theorems.hex_1b.hex_f9.Thm_GlobalTheory_Count_PerpStep_log_sizeQ
import Theorems.hex_c5.hex_74.Thm_GlobalTheory_Count_PerpStep_largest_bound
import Theorems.hex_a3.hex_88.Thm_GlobalTheory_Count_PerpStep_nd_sat
import Theorems.hex_c4.hex_57.Thm_GlobalTheory_Count_PerpStep_le_of_slopes
import Theorems.hex_19.hex_17.Thm_GlobalTheory_Count_PerpStep_perpIn_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4b.hex_78.Thm_Formalism_HN_DualPolygon_ht_bot
import Theorems.hex_43.hex_d1.Thm_Formalism_HN_muChar
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_01.hex_af.Thm_GlobalTheory_CountSteps_steps
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA), ht (bas I) (frm I x) (lamX I x) = 1 ∧ (1 ≤ I.n → largestSize (bas I) (frm I x) (lamX I x) = (least I x)⁻¹) ∧ (∀ t : ℝ, 0 < t → perpIn I x (stepLe I x t) = stepLt I x t⁻¹ ∧ perpIn I x (stepLt I x t) = stepLe I x t⁻¹) ∧ ∀ S S' : Submodule (𝓞 I.E) (Fin I.n → I.E), IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) S → IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) S' → S ≤ S' → IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (perpIn I x S) ∧ rkK (perpIn I x S) + rkK S = I.n ∧ perpIn I x (perpIn I x S) = S ∧ perpIn I x S' ≤ perpIn I x S ∧ htQ (bas I) (frm I x) (perpIn I x S) (perpIn I x S') = (htQ (bas I) (frm I x) S' S)⁻¹ := by
  intro I x
  obtain ⟨-, hA, hsp, hd, -⟩ := GlobalTheory.PointLattice.lamX_selfDual I x
  obtain ⟨htc, -, -, -, hw⟩ := GlobalTheory.Count.FrameMajorant.frames_give_majorants I x
  have hX : ∀ v, IsUnit (frm I x v).det := fun v => (hw v).1
  have key := perp_key I.J_herm I.J_det I.cm.cmUnram.2.1 (frm I x) hX
    (fun v => ⟨_, (hw v).2.1⟩) (lamX I x) hA hsp hd
  simp only [perpIn_eq]
  set A := lamX I x with hAdef
  set X := frm I x with hXdef
  set b := bas I with hb
  set ρ := Formalism.HermitianLatticesTheory.realize b X with hρ
  obtain ⟨lA, rA, pA⟩ := plLat _ _ _ b X hX A hA
  have hSB := satBasic (𝓞 I.E) _ _ ρ A lA
  have hfg : ∀ {N}, N ≤ A → N.FG := fun h => Submodule.FG.of_le hA h
  have psat : ∀ S, IsSat ρ A (perp I.J A S) := fun S => sat_inf b X hX A hA _
  have panti : ∀ {S S'}, S ≤ S' → perp I.J A S' ≤ perp I.J A S := by
    intro S S' h y hy
    rw [mem_perp] at hy ⊢
    exact ⟨hy.1, fun s hs => hy.2 s (h hs)⟩
  have hrkA : rkK A = I.n := by
    unfold rkK
    rw [hsp, finrank_top]
    simp
  have prk : ∀ S, IsSat ρ A S → rk ρ (perp I.J A S) + rk ρ S = rk ρ A := by
    intro S hS
    rw [(plLat _ _ _ b X hX _ (hfg hS.1)).2.1, (plLat _ _ _ b X hX _ (hfg (psat S).1)).2.1, rA,
      hrkA, ← mul_add, (key S hS).1]
  have prk' : ∀ S, IsSat ρ A S → (rk ρ (perp I.J A S) : ℝ) = rk ρ A - rk ρ S := by
    intro S hS
    rw [← prk S hS]
    push_cast
    ring
  have pp : ∀ S, IsSat ρ A S → perp I.J A (perp I.J A S) = S := by
    intro S hS
    refine hSB.2.2.1 S _ hS (fun y hy => ?_) (psat _).1 ?_
    · rw [mem_perp]
      refine ⟨hS.1 hy, fun s hs => ?_⟩
      rw [hform_swap I.J_herm, ((mem_perp _ _ _ _).1 hs).2 y hy, star_zero]
    · have h1 := prk S hS
      have h2 := prk _ (psat S)
      omega
  have pbot : perp I.J A ⊥ = A := by
    ext y
    rw [mem_perp]
    refine ⟨fun h => h.1, fun h => ⟨h, fun s hs => ?_⟩⟩
    rw [(Submodule.mem_bot _).1 hs]
    simp [Formalism.UG.hform]
  have ht1 : ht b X A = 1 := by
    have h := (key ⊥ hSB.2.2.2.2.2.1).2
    rw [pbot, DualPolygon.ht_bot] at h
    change ht b X A * ht b X A = 1 at h
    nlinarith
  have pnd : ∀ S, IsSat ρ A S → nd b X (perp I.J A S) = nd b X S := by
    intro S hS
    have h := (key S hS).2
    change ht b X _ * ht b X A = ht b X S at h
    rw [ht1, mul_one, ht_eq b X hX _ (hfg hS.1), ht_eq b X hX _ (hfg (psat S).1)] at h
    exact neg_injective (Real.exp_injective h)
  have ndA : nd b X A = 0 := by
    rw [ht_eq b X hX A hA, Real.exp_eq_one_iff] at ht1
    linarith
  have step : ∀ t : ℝ, 0 < t → perp I.J A (stepLe I x t) = stepLt I x t⁻¹ := by
    intro t ht
    obtain ⟨sB, -, -, -, b1, -, b2, -⟩ := GlobalTheory.CountSteps.steps I x t ht
    obtain ⟨-, sQ, -, -, -, q1, -, q2, -⟩ := GlobalTheory.CountSteps.steps I x t⁻¹ (inv_pos.2 ht)
    set B := stepLe I x t
    set Q := stepLt I x t⁻¹
    apply le_antisymm
    · refine le_of_slopes b X hX hA (Real.log t) (psat B) sQ ?_ ?_
      · intro M hM hlt
        have h1 : B < perp I.J A M := by
          refine lt_of_le_of_ne ((pp B sB).symm.le.trans (panti hlt.le)) fun e => hlt.ne ?_
          rw [e, pp M hM]
        have h2 := b2 _ h1 (psat M).1
        have h3 := rk_lt b X hX hA sB h1 (psat M).1
        rw [log_sizeQ b X hX hA sB h1 (psat M).1, ← Real.log_lt_iff_lt_exp ht,
          lt_div_iff₀ (sub_pos.2 h3), pnd M hM, prk' M hM] at h2
        rw [pnd B sB, prk' B sB]
        linarith
      · intro M hM hle
        rcases hle.eq_or_lt with rfl | hlt
        · exact le_rfl
        have h2 := q2 _ hlt hM.1
        have h3 := rk_lt b X hX hA sQ hlt hM.1
        rw [log_sizeQ b X hX hA sQ hlt hM.1, ← Real.log_le_iff_le_exp (inv_pos.2 ht),
          le_div_iff₀ (sub_pos.2 h3), Real.log_inv] at h2
        linarith
    · refine le_of_slopes b X hX hA (Real.log t) sQ (psat B) ?_ ?_
      · intro M hM hlt
        have h0 : Q ≠ ⊥ := ne_bot_of_gt hlt
        obtain ⟨h1, h2⟩ := largest_bound b X hX (hfg sQ.1) h0 hlt.le
        have h3 := rk_lt b X hX hA hM hlt sQ.1
        have h4 := Real.log_lt_log h1 (q1 h0)
        rw [Real.log_inv] at h4
        have h5 := mul_lt_mul_of_pos_right h4 (sub_pos.2 h3)
        linarith
      · intro M hM hle
        have h1 : perp I.J A M ≤ B := (panti hle).trans (pp B sB).le
        rw [pnd B sB, prk' B sB, ← pnd M hM]
        have h6 := prk' M hM
        rcases h1.eq_or_lt with e | hlt
        · rw [e] at h6 ⊢
          rw [h6]
          linarith
        have h0 : B ≠ ⊥ := ne_bot_of_gt hlt
        obtain ⟨h1, h2⟩ := largest_bound b X hX (hfg sB.1) h0 hlt.le
        have h3 := rk_lt b X hX hA (psat M) hlt sB.1
        have h4 := Real.log_le_log h1 (b1 h0)
        have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.2 h3).le
        rw [h6] at h2 h5
        linarith
  refine ⟨ht1, fun hn => ?_, fun t ht => ⟨step t ht, ?_⟩, fun S S' hS hS' hle =>
    ⟨psat S, (key S hS).1, pp S hS, panti hle, ?_⟩⟩
  · have hA0 : A ≠ ⊥ := by
      intro e
      have h0 : rkK (⊥ : Submodule (𝓞 I.E) (Fin I.n → I.E)) = 0 := by simp [rkK]
      rw [e, h0] at hrkA
      omega
    obtain ⟨-, -, -, s1, s2, -⟩ := sizeMu _ _ _ b X hX A hA hA0
    change leastSize b X A = Real.exp (cK I.E - muMax ρ A) at s1
    change largestSize b X A = Real.exp (cK I.E - muMin ρ A) at s2
    change largestSize b X A = (leastSize b X A)⁻¹
    obtain ⟨m1, m2, -⟩ := muChar (𝓞 I.E) _ _ ρ A lA hA0
    have e : muMin ρ A = 2 * cK I.E - muMax ρ A := by
      apply le_antisymm
      · have h : muMax ρ A ≤ 2 * cK I.E - muMin ρ A := by
          rw [m1]
          intro N hN
          obtain ⟨N', -, n2, n3, n4⟩ := nd_sat b X hX hA hN
          have h1 := (m2 _).1 le_rfl _ (psat N').1
          have h2 := pnd N' n2
          have h3 := prk' N' n2
          unfold nd at h2 n4 ndA
          rw [← hρ] at h2 n4 ndA
          rw [h3] at h1 h2
          rw [n3] at h1 h2 n4
          linarith
        linarith
      · rw [m2]
        intro N hN
        obtain ⟨N', -, n2, n3, n4⟩ := nd_sat b X hX hA hN
        have h1 := (m1 _).1 le_rfl _ (psat N').1
        have h2 := pnd N' n2
        have h3 := prk' N' n2
        unfold nd at h2 n4 ndA
        rw [← hρ] at h2 n4 ndA
        rw [h3] at h1 h2
        rw [n3] at h1 h2 n4
        linarith
    rw [s1, s2, e, ← Real.exp_neg]
    congr 1
    ring
  · have h := step t⁻¹ (inv_pos.2 ht)
    rw [inv_inv] at h
    rw [← h, pp _ (GlobalTheory.CountSteps.steps I x t⁻¹ (inv_pos.2 ht)).1]
  · rw [htQ_eq b X hX _ _ (hfg (psat S).1) (sat_mono b X (psat S') (panti hle) (psat S).1),
      htQ_eq b X hX _ _ (hfg hS'.1) (sat_mono b X hS hle hS'.1), pnd S hS, pnd S' hS',
      ← Real.exp_neg, neg_sub]
end GlobalTheory.Count.PerpStep
