-- Prove2me | solution 1 for GlobalTheory.Hk3.SepLift.parts_eq_of_labW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:46:51.999057+00:00
-- url     : https://prove2.me/submissions/b820add4-197e-425c-a9f2-9bda3c38bfc6

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrimeStatement
import Definitions.hex_a9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperatorsStatement
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoSidedHeckePartnerInertPrimeStatement
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrimeStatement
import Definitions.hex_a4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamilySplitOperatorsEqLabelOperatorsModels
import Definitions.hex_3d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorsLiftsRationalSelfAdjointLabelStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualAntitoneListIffInertPrimeHeckeExponentsStatement
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_db.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlacesStatement
import Definitions.hex_38.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsEqOfSameEigensystemThetaAdjoint
import Theorems.hex_db.hex_03.Thm_GlobalTheory_Hk3_SepLift_blockProd_map_ne_zero
import Theorems.hex_d1.hex_5c.Thm_GlobalTheory_Hk3_SepLift_endV_ext
import Theorems.hex_a8.hex_4e.Thm_GlobalTheory_Hk3_SepLift_evC_single
import Theorems.hex_e2.hex_76.Thm_GlobalTheory_Hk3_SepLift_evC_splitC
import Theorems.hex_3c.hex_07.Thm_GlobalTheory_Hk3_SepLift_heckePoly_cancel
import Theorems.hex_68.hex_13.Thm_GlobalTheory_Hk3_SepLift_opsV_nonlab
import Theorems.hex_f1.hex_6a.Thm_GlobalTheory_Hk3_SepLift_opsV_sum
import Theorems.hex_cd.hex_94.Thm_GlobalTheory_Hk3_SepLift_q_ne_zero
import Theorems.hex_f0.hex_aa.Thm_GlobalTheory_SplitHeckeLabel_split_ops
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_T_heckeCharacterisation_places_of_weakCharacterisation
import Theorems.hex_51.hex_9d.Thm_GlobalTheory_T_hyperspecialFixesAllChainVacua_at_inert_prime
import Theorems.hex_6e.hex_4c.Thm_GlobalTheory_T_inertHeckeOperators_lifts_rational_selfAdjoint_labels
import Theorems.hex_16.hex_93.Thm_GlobalTheory_T_isSphericalDoubleCosetLabel_iff_decreasing
import Theorems.hex_a7.hex_c1.Thm_GlobalTheory_T_realization_family_normal_operators
import Theorems.hex_42.hex_a5.Thm_GlobalTheory_T_selfDual_antitone_list_iff_inertPrimeHeckeExponents
import Theorems.hex_9c.hex_00.Thm_GlobalTheory_T_thetaLift_transfer_heckePoly_splitPrime
import Theorems.hex_dd.hex_b1.Thm_GlobalTheory_T_theta_intertwines_matched_operators
import Theorems.hex_22.hex_19.Thm_GlobalTheory_T_twoSidedHeckePartner_inertPrime
import Theorems.hex_11.hex_46.Thm_GlobalTheory_T_weight_cocharacter_eq_of_good_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SepLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 8000000
theorem solution : HoweUnram → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), GlobalTheory.Chain.LiftInteg D → R.WeakCharacterisation F → R.toRealDat.ExAt → SchurAll R.toRealDat → InertJunk A3 → (∀ χ ∈ A3.A.X, IsAbsIrrChar χ) → ∀ j pl cV cW, LiftDict R j A3.A.μ0 pl cV cW → ∀ c c', ∀ w ∈ R.Wc' j c, ∀ w' ∈ R.Wc' j c', LinearMap.adjoint (R.thG j A3.A.μ0) w ≠ 0 → LinearMap.adjoint (R.thG j A3.A.μ0) w' ≠ 0 → labW j pl cW c = labW j pl cW c' → R.Wc' j c = R.Wc' j c' := by
  intro hHowe D G _ _ Pl0 I0 T A3 Ks _ _ _ R F hInt hCW hEx hSch _ hAbs j pl cV cW hLD c c' w hw w' hw' hy hy' hlab
  obtain ⟨hCoreF, hSF, hOkI, hOnto, -, hWc, -⟩ := GlobalTheory.T.heckeCharacterisation_places_of_weakCharacterisation R F hCW
  have hCore := hCoreF hEx
  have hw2 : w ∈ Wcc R.toRealDat R.SF j c := (hWc j c) ▸ hw
  have hw2' : w' ∈ Wcc R.toRealDat R.SF j c' := (hWc j c') ▸ hw'
  rw [hWc, hWc]
  obtain ⟨-, hOps⟩ := GlobalTheory.T.realization_family_normal_operators R.toRealDat F.lv2 hCore.lev hCore.fam hCore.models
  obtain ⟨hV, hVops, -⟩ := hOps j A3.A.μ0
  have hM := hCore.models
  obtain ⟨y, hydef⟩ : ∃ y, y = LinearMap.adjoint (R.thG j A3.A.μ0) w := ⟨_, rfl⟩
  obtain ⟨y', hy'def⟩ : ∃ y', y' = LinearMap.adjoint (R.thG j A3.A.μ0) w' := ⟨_, rfl⟩
  rw [← hydef] at hy
  rw [← hy'def] at hy'

  have hsys : ∀ P, Good R.toRealDat A3.A.μ0 P → ∀ cV0 cW0, MatchW R.toRealDat j A3.A.μ0 P cV0 cW0 →
      hV P cV0 y = evC (Wc D j) P (c P) cW0 • y ∧ hV P cV0 y' = evC (Wc D j) P (c' P) cW0 • y' := by
    intro P hP cV0 cW0 hm
    have h := (GlobalTheory.T.theta_intertwines_matched_operators R.toRealDat F.lv2 hCore hSch hAbs R.SF hSF j A3.A.μ0 P hP cV0 cW0 hm hV hVops).2
    rw [hydef, hy'def]
    exact ⟨h c w hw2, h c' w' hw2'⟩

  have hfam : ∀ i, hV (pl i) (cV i) y = labW j pl cW c i • y ∧ hV (pl i) (cV i) y' = labW j pl cW c i • y' := by
    intro i
    have hg := hLD.good i
    have hm := hLD.mat i
    have h12 := hsys (pl i) hg (cV i) (cW i) hm
    have hl : labW j pl cW c' i = labW j pl cW c i := (congrFun hlab i).symm
    exact ⟨h12.1, h12.2.trans (congrArg (fun μ : ℂ => μ • y') hl)⟩
  have hcancel : ∀ μ ν : ℂ, μ • y = ν • y → μ = ν := fun μ ν h => smul_left_injective ℂ hy h
  have hcancel' : ∀ μ ν : ℂ, μ • y' = ν • y' → μ = ν := fun μ ν h => smul_left_injective ℂ hy' h
  have hne : ∀ {u : (R.HW j (sg0 D A3.A)).H} {cc}, u ∈ Wcc R.toRealDat R.SF j cc → LinearMap.adjoint (R.thG j A3.A.μ0) u ≠ 0 →
      Wcc R.toRealDat R.SF j cc ≠ ⊥ := by
    intro u cc hu hu0 hbot
    rw [hbot, Submodule.mem_bot] at hu
    exact hu0 (by rw [hu, map_zero])
  refine GlobalTheory.T.weight_cocharacter_eq_of_good_places R.toRealDat F.lv2 hCore R.SF hSF j c c' (hne hw2 (hydef ▸ hy)) (hne hw2' (hy'def ▸ hy')) ?_ ?_
  ·
    intro P hP hconj k hk
    obtain ⟨P0, hP0, rfl⟩ := (hOnto P hP).2 hconj
    obtain ⟨z, hz, hpoly⟩ := GlobalTheory.T.thetaLift_transfer_heckePoly_splitPrime R.toRealDat F.lv2 hCore hSch j A3.A.μ0 ⟨P0, hP0⟩
    have hsplit := (GlobalTheory.SplitHeckeLabel.split_ops R.toRealDat F.lv2 hCore.lev hCore.fam hCore.models).2 j A3.A.μ0 hV hVops
      ⟨P0, hP0⟩
    have heq : ∀ k', k' ≤ (Vc D j).rank →
        ∑ i ∈ Finset.range ((Wc D j).rank + 1), z k' i * c (R.pl P0) (splitLab (Wc D j).rank i) =
          ∑ i ∈ Finset.range ((Wc D j).rank + 1), z k' i * c' (R.pl P0) (splitLab (Wc D j).rank i) := by
      intro k' hk'
      have hm := hz k' hk'
      have h12 := hsys (R.pl P0) hP _ _ hm
      let i0 : (A3.liftI j A3.A.μ0).OpIx := Sum.inl (⟨P0, hP0⟩, k')
      have hop : hV (pl i0) (cV i0) = hV (R.pl P0) (Finsupp.single (splitLab (Vc D j).rank k') 1) := by
        apply endV_ext R.toRealDat hM j A3.A.μ0
        intro x
        have e1 := hLD.op hV hVops i0 x
        have e2 := hsplit k' hk' x
        exact e1.symm.trans e2
      have hf := hfam i0
      have a1 := hcancel _ _ ((h12.1.symm.trans (LinearMap.congr_fun hop y).symm).trans hf.1)
      have a2 := hcancel' _ _ ((h12.2.symm.trans (LinearMap.congr_fun hop y').symm).trans hf.2)
      have b1 := evC_splitC (Wc D j) (R.pl P0) hconj (c (R.pl P0)) (z k')
      have b2 := evC_splitC (Wc D j) (R.pl P0) hconj (c' (R.pl P0)) (z k')
      exact b1.symm.trans (a1.trans (a2.symm.trans b2))
    have hq : A3.A.q P0 ≠ 0 := q_ne_zero R.toRealDat hCore.fam P0
    have hκ : D.what₂.embLL (A3.A.etaVal P0 : D.what₂.LL) * (A3.A.q P0 : ℂ) ^ ((D.R.t + 1) / 2) ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero _).2 (Units.ne_zero _)) (pow_ne_zero _ (Nat.cast_ne_zero.2 hq))
    exact heckePoly_cancel (Vc D j).rank (Wc D j).rank (A3.A.q P0) _ _ z (fun i => c (R.pl P0) (splitLab (Wc D j).rank i))
      (fun i => c' (R.pl P0) (splitLab (Wc D j).rank i)) hq hκ (blockProd_map_ne_zero j A3.A.μ0 ⟨P0, hP0⟩) hpoly heq k hk
  ·
    intro P d hP hconj hd
    obtain ⟨Q, hQ, rfl⟩ := (hOnto P hP).1 hconj
    have hFix := GlobalTheory.T.hyperspecialFixesAllChainVacua_at_inert_prime R F hCW A3.A.μ0 (R.plI Q) hP hconj
    have hTwo := GlobalTheory.T.twoSidedHeckePartner_inertPrime hHowe R.toRealDat F.lv2 hInt hCore hSch A3.A.μ0 (R.plI Q) hP hconj hFix
    obtain ⟨cV', hm⟩ := (hTwo.2 j).2 (Finsupp.single d 1)
    have h12 := hsys (R.plI Q) hP cV' _ hm
    have htie := (hCW.inert.hL j A3.A.μ0).some
    have hIL := GlobalTheory.T.inertHeckeOperators_lifts_rational_selfAdjoint_labels R.toRealDat F.lv2 hCore.lev hCore.fam hCore.models j A3.A.μ0 (A3.okI A3.A.μ0 × List ℕ)
      (fun k => R.plI k.1) (fun k => GlobalTheory.Hk3.labIn (Vc D j).rank k.2) (A3.heckeLI j A3.A.μ0)
      (fun k => Formalism.L2.Col.InertTypeOk (Vc D j).rank k.2)
      (fun k hk => ⟨(hOkI _ k.1 k.1.2).1, (hOkI _ k.1 k.1.2).2,
        ((GlobalTheory.T.selfDual_antitone_list_iff_inertPrimeHeckeExponents _ _).2 ⟨k.2, hk.2.2, hk.1, hk.2.1, rfl⟩).2.1⟩) htie

    have hlabop : ∀ e, ∃ μ : ℂ, hV (R.plI Q) (Finsupp.single e 1) y = μ • y ∧
        hV (R.plI Q) (Finsupp.single e 1) y' = μ • y' := by
      intro e
      by_cases he : GlobalTheory.Hk3.IsLab (Vc D j) (R.plI Q) e
      · obtain ⟨hlen, hpw, hdual⟩ := (GlobalTheory.T.isSphericalDoubleCosetLabel_iff_decreasing (Vc D j) (R.plI Q) e).1 he
        obtain ⟨s, hs2, hspw, hspos, rfl⟩ := (GlobalTheory.T.selfDual_antitone_list_iff_inertPrimeHeckeExponents (Vc D j).rank e).1 ⟨hlen, hpw, hdual hconj⟩
        have hok : Formalism.L2.Col.InertTypeOk (Vc D j).rank s := ⟨hspw, hspos, hs2⟩
        have hop1 := (hIL (⟨Q, hQ⟩, s) hok).2.2.2 hV hVops
        let i0 : (A3.liftI j A3.A.μ0).OpIx := Sum.inr (⟨Q, hQ⟩, s)
        have hop : hV (pl i0) (cV i0) = hV (R.plI Q) (Finsupp.single (GlobalTheory.Hk3.labIn (Vc D j).rank s) 1) := by
          apply endV_ext R.toRealDat hM j A3.A.μ0
          intro x
          have e1 := hLD.op hV hVops i0 x
          have e2 := hop1 x
          exact e1.symm.trans e2
        have hf := hfam i0
        exact ⟨_, (LinearMap.congr_fun hop y).symm.trans hf.1, (LinearMap.congr_fun hop y').symm.trans hf.2⟩
      · refine ⟨0, ?_, ?_⟩
        · rw [opsV_nonlab R.toRealDat hM j A3.A.μ0 hV hVops _ hP e he, zero_smul]
          rfl
        · rw [opsV_nonlab R.toRealDat hM j A3.A.μ0 hV hVops _ hP e he, zero_smul]
          rfl
    choose μ hμ using hlabop
    have hs1 : hV (R.plI Q) cV' y = (cV'.sum fun e a => a * μ e) • y := by
      rw [opsV_sum R.toRealDat hM j A3.A.μ0 hV hVops _ hP cV' y]
      simp only [Finsupp.sum, (hμ _).1, smul_smul, Finset.sum_smul]
    have hs2 : hV (R.plI Q) cV' y' = (cV'.sum fun e a => a * μ e) • y' := by
      rw [opsV_sum R.toRealDat hM j A3.A.μ0 hV hVops _ hP cV' y']
      simp only [Finsupp.sum, (hμ _).2, smul_smul, Finset.sum_smul]
    have f1 := hcancel _ _ (h12.1.symm.trans hs1)
    have f2 := hcancel' _ _ (h12.2.symm.trans hs2)
    rw [evC_single _ _ _ _ hd] at f1 f2
    exact f1.trans f2.symm
