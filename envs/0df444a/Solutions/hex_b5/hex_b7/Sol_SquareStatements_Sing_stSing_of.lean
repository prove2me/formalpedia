-- Prove2me | solution 1 for SquareStatements.Sing.stSing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:31:28.665133+00:00
-- url     : https://prove2.me/submissions/3708e7e5-a98a-402d-9b44-917f54105e4c

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_2e.hex_76.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumFundOnRoot
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_53.hex_8c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SameOrbitTrans
import Theorems.hex_90.hex_94.Thm_SquareStatements_Sing_sameOrbit_symm
import Theorems.hex_81.hex_cd.Thm_SquareStatements_Sing_sameOrbit_trans
import Theorems.hex_39.hex_24.Thm_SquareStatements_Sing_prod_secNorm
import Theorems.hex_8c.hex_14.Thm_SquareStatements_Sing_prod_dy
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_coordsAt_orbit
import Theorems.hex_ef.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_sub_orbit
import Theorems.hex_60.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_valAt_mul
import Theorems.hex_60.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_valAt_unique
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseMetric_frames_of_tie
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_15.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_ptIdeal_centre
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_mul
import Theorems.hex_5f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_unique
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_5a.hex_4c.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_good
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree (valAt)
open scoped ComplexOrder
namespace SquareStatements.Sing
theorem _root_.solution (h0 : C0) (h1 : C1) (h2 : C2) (h5 : C5) (hW : GradedLineNormsW) (hO : GradedLineNormsDualOmega) (h4 : C4) : StSing := by
  intro E _ _ _ H D l Xo c Y S _ K _ ι _ Φ _ y M 𝔐 tie n BM 𝔐' Fl xdeg e sing hBM htot hsd hho a w hw x hx horb
  classical
  obtain ⟨τ, i⟩ := a
  obtain ⟨⟨pr, j, hov, -, hV, hbW, hbO⟩, -, hdy, he⟩ := htot
  have hT : Tot tie 𝔐' Fl pr j := ⟨hov, hV, hbW, hbO⟩
  obtain ⟨z, -, hz⟩ := (GlobalTheory.T.complex_points_iff_centres 𝔐'.X Φ 𝔐'.ξ K ι y 𝔐'.tie w).1 hw
  obtain ⟨q, hq⟩ := BM.O_cover x
  have hF := BM.isFrame q
  have hC0 := fun w' hw' => h0 E H D l Xo c Y S K ι Φ y M 𝔐 𝔐' pr j z w' hov hw'
  have hl : CoordsAt 𝔐.ξ M.x (z ≫ pr) (BM.Rb.lift x x) := Chg.coordsAt_orbit (hC0 w hz).1 (sameOrbit_symm horb)
  have hgood : ∀ w', CoordsAt 𝔐'.ξ y z w' → M.GoodAt (BM.F q) (mCoordIdeal (basePart M.blk w')) := fun w' hw' => by
    rw [← ptIdeal_centre (hC0 w' hw').1 (𝔐.all _), ptIdeal_centre hl (𝔐.all _)]
    exact BM.good q x hq
  have hint : 𝔐'.Interior z := (hC0 w hz).2.1.2 ((hBM.interior x _ hl).1 hx)
  obtain ⟨hfW, hfO⟩ := BM.frames_of_tie tie hq hl τ
  obtain ⟨B, h, hA⟩ := h1 E H D l Xo c Y S K ι Φ y M 𝔐 tie 𝔐' Fl pr j z (BM.F q) τ hT hF hfW hfO
  obtain ⟨hGb, hGp⟩ := BM.G_pos q τ x ⟨hq, hx⟩
  obtain ⟨hμ, hsum⟩ := h4 D.p D.q _ h hGb hGp hA.2.2.2.1 hA.2.2.2.2.1
  obtain ⟨hdF, hsum⟩ := hsum i
  have hsec : ∀ w', CoordsAt 𝔐'.ξ y z w' → ∀ m, SecNorm 𝔐'.ξ y (sing (τ, m)) (e (τ, m)) z w'
      (B (col D.p D.q m) (col D.p D.q m)) (mu D.p D.q (hᴴ * BM.G q τ x * h) m) := fun w' hw' m => by
    have := hho (τ, m) z w' hw' hint
    by_cases hm : (m : ℕ) < D.p
    · have e2 : HodgeCpt.rootIdx D (τ, m) = ⟨.inl τ, ⟨m, hm⟩⟩ := dif_pos hm
      have e3 : HodgeCpt.rootSgn D (τ, m) = 1 := if_pos hm
      rw [e2, e3] at this
      have h3 := this _ _ (hW E H D l Xo c Y S K ι Φ y M 𝔐 tie 𝔐' Fl pr j z (BM.F q) τ B h _ hT hF hfW hA hGb hGp hint
        (hBM.gramW q τ x ⟨hq, hx⟩ _ hl) ⟨m, hm⟩)
      rw [zpow_one, zpow_one] at h3
      rw [col, mu, dif_pos hm, if_pos hm]
      exact h3
    · have hm2 := m.2
      have e2 : HodgeCpt.rootIdx D (τ, m) = ⟨.inr τ, ⟨D.p + D.q - 1 - m, by show _ < D.q; omega⟩⟩ := dif_neg hm
      have e3 : HodgeCpt.rootSgn D (τ, m) = -1 := if_neg hm
      rw [e2, e3] at this
      have h3 := this _ _ (hO E H D l Xo c Y S K ι Φ y M 𝔐 tie 𝔐' Fl pr j z (BM.F q) τ B h _ hT hF hfO hA hGb hGp hint
        (hBM.gramO q τ x ⟨hq, hx⟩ _ hl) ⟨D.p + D.q - 1 - m, by omega⟩)
      rw [_root_.zpow_neg_one, _root_.zpow_neg_one, inv_inv] at h3
      have e4 : (⟨D.p + D.q - 1 - m, by omega⟩ : Fin D.q).rev = ⟨m - D.p, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [e4] at h3
      rw [col, mu, dif_neg hm, if_neg hm]
      exact h3
  have hdy' : M.dy (τ, i) = -∑ m ∈ Finset.Iic i, (sing (τ, m)).a := by simp only [hsd]; exact hdy τ i
  have hdeg : (Top.combLine sing (Cmp.fundOnRoot (τ, i))).a = (BM.hom (τ, i)).a := by
    show ∑ r, _ • (sing r).a = _
    rw [RootFieldNumerics.Sq.sum_fundOnRoot, BM.hom_deg, hdy']
  have hlog : ∀ w' : (Σ k, ι k) → ℂ, (∀ k, ∃ m, w' ⟨k, m⟩ ≠ 0) →
      Real.log ((Top.combLine sing (Cmp.fundOnRoot (τ, i))).h w') =
        -∑ m ∈ Finset.Iic i, Real.log ((sing (τ, m)).h w') := fun w' hw' =>
    (RootFieldNumerics.Sq.log_combLine _ _ hw').trans (RootFieldNumerics.Sq.sum_fundOnRoot _ _)

  suffices hs : ∃ w', SameOrbit w' w ∧ Real.log ((Top.combLine sing (Cmp.fundOnRoot (τ, i))).h w') =
      Real.log ((BM.hom (τ, i)).h w') by
    obtain ⟨w', ho, h'⟩ := hs
    have := Chg.log_sub_orbit hdeg ho hw.1
    linarith

  have hw0 : ∀ k : NonPluckerBlocks M.blk, w ⟨k.1, (BM.F q).c k⟩ ≠ 0 := fun k h' => (hgood w hz).1 k (by
    rw [mCoordIdeal, RingHom.mem_ker, mConeMap, MvPolynomial.aeval_X]
    show MvPolynomial.C (w ⟨k.1, (BM.F q).c k⟩) * _ = 0
    rw [h', MvPolynomial.C_0, zero_mul])
  let s₁ : K → ℂ := fun k => if hk : ∀ p, M.blk p ≠ some k then (w ⟨k, (BM.F q).c ⟨k, hk⟩⟩)⁻¹ else 1
  have hs₁ : ∀ k, s₁ k ≠ 0 := fun k => by
    simp only [s₁]
    split_ifs with hk
    · exact inv_ne_zero (hw0 ⟨k, hk⟩)
    · exact one_ne_zero
  obtain ⟨w₁, ho₁, hn₁⟩ : ∃ w₁, SameOrbit w₁ w ∧ ∀ k, basePart M.blk w₁ ⟨k, (BM.F q).c k⟩ = 1 :=
    ⟨fun p => s₁ p.1 * w p, ⟨s₁, hs₁, rfl⟩, fun k => by
      show s₁ k.1 * w ⟨k.1, (BM.F q).c k⟩ = 1
      simp only [s₁]
      rw [dif_pos k.2]
      exact inv_mul_cancel₀ (hw0 k)⟩
  have hz₁ := Chg.coordsAt_orbit hz ho₁
  have hx0 : ∀ k, M.x ⟨k, (BM.F q).c k⟩ ≠ 0 := fun k =>
    ((hC0 w₁ hz₁).1.2 k _ (by rw [hn₁]; exact isUnit_one)).1

  have main : ∀ w', CoordsAt 𝔐'.ξ y z w' → (∀ k, basePart M.blk w' ⟨k, (BM.F q).c k⟩ = 1) →
      ∃ cc : ∀ k, ι k, (∀ k, w' ⟨k, cc k⟩ ≠ 0) ∧ ∃ U : ℂ,
        ValAt 𝔐'.ξ z ((∏ a ∈ Finset.Iic i, B (col D.p D.q a) (col D.p D.q a)) * detFac D.p i (M.g τ) *
          ((M.blk (τ, i)).elim (algebraMap M.Ω Φ (M.lam (τ, i))) (fun _ => 1) *
            (M.blk (τ, i)).elim 1 fun k => y ⟨k, cc k⟩) *
          ∏ k', algebraMap M.Ω Φ (M.x ⟨k', (BM.F q).c k'⟩) ^ (-M.b (τ, i) k')) U ∧
        Real.log ((Top.combLine sing (Cmp.fundOnRoot (τ, i))).h w') =
          blockPot D.p i (BM.G q τ x) h + Real.log ‖detFac D.p i h‖ - Real.log ‖U‖ +
            Real.log ((M.blk (τ, i)).elim 1 fun k => ‖w' ⟨k, cc k⟩‖) := fun w' hw' hn => by
    choose c₀ hc₀ using hw'.1
    let cc : ∀ k, ι k := fun k => if hk : ∀ p, M.blk p ≠ some k then (BM.F q).c ⟨k, hk⟩ else c₀ k
    have hcb : ∀ k : NonPluckerBlocks M.blk, cc k.1 = (BM.F q).c k := fun k => dif_pos k.2
    have hcc : ∀ k, w' ⟨k, cc k⟩ ≠ 0 := fun k => by
      by_cases hk : ∀ p, M.blk p ≠ some k
      · rw [hcb ⟨k, hk⟩]
        exact (hn ⟨k, hk⟩).trans_ne one_ne_zero
      · rw [show cc k = c₀ k from dif_neg hk]
        exact (hc₀ k).ne_zero
    obtain ⟨U, hU, hU'⟩ := prod_secNorm (𝔐'.all _) hw' (Finset.Iic i) (fun m => sing (τ, m)) (fun m => e (τ, m)) _ _ _
      (hsec w' hw') hμ hdy' cc hcc
    refine ⟨cc, hcc, U, ?_, ?_⟩
    · convert hU using 1
      rw [prod_dy M (τ, i) fun k => y ⟨k, cc k⟩, eq_inv_of_mul_eq_one_right ((mul_assoc _ _ _).symm.trans (he τ i)) |>.symm]
      have : ∀ k' : NonPluckerBlocks M.blk, y ⟨k'.1, cc k'.1⟩ = algebraMap M.Ω Φ (M.x ⟨k', (BM.F q).c k'⟩) := fun k' => by
        rw [hcb]; exact M.y_base ⟨k', _⟩
      simp only [this]
      ring
    · rw [hlog w' fun k => ⟨cc k, hcc k⟩, hU', hsum, prod_dy M (τ, i) fun k => ‖w' ⟨k, cc k⟩‖]
      have : ∀ k' : NonPluckerBlocks M.blk, ‖w' ⟨k'.1, cc k'.1⟩‖ = 1 := fun k' => by
        rw [hcb, show w' ⟨k'.1, (BM.F q).c k'⟩ = 1 from hn k', norm_one]
      simp only [this, _root_.one_zpow, Finset.prod_const_one, mul_one]
  have hmem : ∀ w', CoordsAt 𝔐'.ξ y z w' → w' ∈ mcPts (mCoordIdeal y) := fun w' hw' =>
    (GlobalTheory.T.complex_points_iff_centres 𝔐'.X Φ 𝔐'.ξ K ι y 𝔐'.tie w').2 ⟨z, 𝔐'.all _, hw'⟩
  have hbo : ∀ w', SameOrbit w' w → SameOrbit (basePart M.blk w') (BM.Rb.lift x x) := fun w' ho => by
    refine sameOrbit_trans ?_ horb
    obtain ⟨s, hs, rfl⟩ := ho
    exact ⟨fun k => s k.1, fun k => hs k.1, rfl⟩
  have hC2 := h2 E H D l Xo c Y S K ι Φ y M 𝔐' z (basePart M.blk w₁) (BM.F q) τ B h hF (hgood w₁ hz₁)
    (hC0 w₁ hz₁).2.2.2 hx0 hA i
  have hdn : ‖detFac D.p i h‖ ≠ 0 := norm_ne_zero_iff.2 hdF
  rcases hb : M.blk (τ, i) with _ | k₀
  · obtain ⟨cc, -, U, hU, hU'⟩ := main w₁ hz₁ hn₁
    obtain ⟨hυ, hv⟩ := hC2.2 hb
    rw [hb] at hU hU'
    simp only [Option.elim_none, mul_one] at hU hU'
    have eU := CoordModel.valAt_unique 𝔐'.tie.gen hU hv
    refine ⟨w₁, ho₁, ?_⟩
    rw [hU', (BM.induced q x ⟨hq, hx⟩ (τ, i) w₁ (hmem _ hz₁) (hbo _ ho₁) hn₁ h hA.2.2.2.1 hA.2.2.2.2.1).2 hb, eU,
      norm_mul, Real.log_mul hdn (norm_ne_zero_iff.2 hυ), Real.log_one]
    ring
  · let Pl : ι k₀ → ℂ := fun m => ∑ I, valAt M.x ((BM.F q).u ⟨k₀, m⟩ I) (basePart M.blk w₁) *
      minorIJ h I (stepCols (D.p + D.q) D.p i)
    have hv := hC2.1 k₀ hb
    obtain ⟨m₁, hm₁⟩ := hz₁.1 k₀
    obtain ⟨hy₁, hr⟩ := hz₁.2 k₀ m₁ hm₁
    have hP : ∀ m, ∃ r, w₁ ⟨k₀, m⟩ = r * w₁ ⟨k₀, m₁⟩ ∧ Pl m = r * Pl m₁ := fun m => by
      obtain ⟨r, hr1, hr2⟩ := hr m
      refine ⟨r, hr2, mul_left_cancel₀ hdF ?_⟩
      have h3 := CoordModel.valAt_mul hr1 (hv m₁)
      have h6 := hv m
      rw [show (∏ a ∈ Finset.Iic i, B (col D.p D.q a) (col D.p D.q a)) * detFac D.p i (M.g τ) * y ⟨k₀, m⟩ *
          ∏ k', algebraMap M.Ω Φ (M.x ⟨k', (BM.F q).c k'⟩) ^ (-M.b (τ, i) k') =
        y ⟨k₀, m⟩ / y ⟨k₀, m₁⟩ * ((∏ a ∈ Finset.Iic i, B (col D.p D.q a) (col D.p D.q a)) * detFac D.p i (M.g τ) *
          y ⟨k₀, m₁⟩ * ∏ k', algebraMap M.Ω Φ (M.x ⟨k', (BM.F q).c k'⟩) ^ (-M.b (τ, i) k')) by field_simp] at h6
      rw [CoordModel.valAt_unique 𝔐'.tie.gen h6 h3]
      simp only [Pl]
      ring
    have hbm : basePart M.blk w₁ ∈ mcPts (mCoordIdeal M.x) :=
      (GlobalTheory.T.complex_points_iff_centres 𝔐.X M.Ω 𝔐.ξ _ _ M.x 𝔐.tie _).2 ⟨_, 𝔐.all _, (hC0 w₁ hz₁).1⟩
    obtain ⟨m₀, hm₀⟩ := h5 K ι Φ y _ _ _ M _ (BM.F q) h (τ, i) k₀ hbm hF (hgood w₁ hz₁) hA.2.2.2.1 hA.2.2.2.2.1 hb
    have hP₁ : Pl m₁ ≠ 0 := fun h' => by
      obtain ⟨r, -, hr2⟩ := hP m₀
      exact hm₀ (hr2.trans (by rw [h', mul_zero]))
    let s₂ : K → ℂ := fun k => if k = k₀ then Pl m₁ / w₁ ⟨k₀, m₁⟩ else 1
    have hs₂ : ∀ k, s₂ k ≠ 0 := fun k => by
      simp only [s₂]
      split_ifs
      · exact div_ne_zero hP₁ hm₁.ne_zero
      · exact one_ne_zero
    let w₂ : (Σ k, ι k) → ℂ := fun p => s₂ p.1 * w₁ p
    have ho₂ : SameOrbit w₂ w := sameOrbit_trans ⟨s₂, hs₂, rfl⟩ ho₁
    have hz₂ := Chg.coordsAt_orbit hz ho₂
    have eb : basePart M.blk w₂ = basePart M.blk w₁ := funext fun p => by
      show s₂ p.1.1 * w₁ ⟨p.1.1, p.2⟩ = w₁ ⟨p.1.1, p.2⟩
      rw [show s₂ p.1.1 = 1 from if_neg fun e' => p.1.2 (τ, i) (hb.trans (congrArg some e'.symm)), one_mul]
    have hex : ∀ m, w₂ ⟨k₀, m⟩ = Pl m := fun m => by
      obtain ⟨r, hr1, hr2⟩ := hP m
      show s₂ k₀ * w₁ ⟨k₀, m⟩ = _
      rw [show s₂ k₀ = Pl m₁ / w₁ ⟨k₀, m₁⟩ from if_pos rfl, hr1, hr2]
      have := hm₁.ne_zero
      field_simp
    have hn₂ : ∀ k, basePart M.blk w₂ ⟨k, (BM.F q).c k⟩ = 1 := by rw [eb]; exact hn₁
    obtain ⟨cc, hcc, U, hU, hU'⟩ := main w₂ hz₂ hn₂
    rw [hb] at hU hU'
    simp only [Option.elim_some, one_mul] at hU hU'
    have eU := CoordModel.valAt_unique 𝔐'.tie.gen hU (hv (cc k₀))
    refine ⟨w₂, ho₂, ?_⟩
    have hne : ‖Pl (cc k₀)‖ ≠ 0 := norm_ne_zero_iff.2 (hex _ ▸ hcc k₀)
    rw [hU', (BM.induced q x ⟨hq, hx⟩ (τ, i) w₂ (hmem _ hz₂) (hbo _ ho₂) hn₂ h hA.2.2.2.1 hA.2.2.2.2.1).1 k₀ hb
      (by rw [eb]; exact hex), eU, norm_mul, hex]
    rw [show ‖∑ I, valAt M.x ((BM.F q).u ⟨k₀, cc k₀⟩ I) (basePart M.blk w₁) *
      minorIJ h I (stepCols (D.p + D.q) D.p i)‖ = ‖Pl (cc k₀)‖ from rfl, Real.log_mul hdn hne]
    ring
end SquareStatements.Sing
