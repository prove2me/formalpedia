-- Prove2me | solution 1 for PositivityTheory.Xgp.t_c_sqsys
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:52:31.779252+00:00
-- url     : https://prove2.me/submissions/91beed94-e815-418d-8c2f-0115a2b41e81

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_82.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystemStatement
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijectiveStatement
import Definitions.hex_3e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersection
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
import Definitions.hex_66.hex_99.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSwap
import Definitions.hex_34.hex_71.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWSec
import Definitions.hex_34.hex_f4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_WCoZero
import Definitions.hex_f8.hex_1a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapAevalInt
import Definitions.hex_08.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapsToTwoFlagFramesOrthogonalOfIsometry
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Definitions.hex_f3.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSqsys
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_refl
import Theorems.hex_c8.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_IsImg_orbit
import Theorems.hex_5d.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_holoMap_comp
import Theorems.hex_56.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_isMultiHomog_mul
import Theorems.hex_06.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqFirst_isSmoothHerm_of_pull
import Theorems.hex_35.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_fst_ne
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_self
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_a
import Theorems.hex_85.hex_71.Thm_GlobalTheory_T_flag_adjacent_swap_square_system
import Theorems.hex_09.hex_c6.Thm_GlobalTheory_T_flag_analytic_projection_bijective
import Theorems.hex_1e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_isBlockMap_v__575f371c1ad8
import Theorems.hex_65.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_proof_3560c486411f
import Theorems.hex_d3.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_full_2bef73e25aa8
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isPullHerm_pullHerm_924295e2684a
import Theorems.hex_96.hex_ee.Thm_P2M_PositivityTheory_Xgp_c_algsq_isBlockMap_v__997b00cbfa29
import Theorems.hex_80.hex_a8.Thm_PositivityTheory_Xgp_c_algsq_lc
import Theorems.hex_81.hex_47.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_comp
import Theorems.hex_2e.hex_d1.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_congr
import Theorems.hex_e1.hex_ca.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_sub
import Theorems.hex_85.hex_3e.Thm_PositivityTheory_Xgp_c_sqsys_Sw_arith
import Theorems.hex_90.hex_66.Thm_PositivityTheory_Xgp_c_sqsys_Sw_snd_mem
import Theorems.hex_0c.hex_a5.Thm_PositivityTheory_Xgp_c_sqsys_fst_mem
import Theorems.hex_d2.hex_61.Thm_PositivityTheory_Xgp_c_sqsys_log_comb
import Theorems.hex_bc.hex_10.Thm_PositivityTheory_Xgp_c_sqsys_mapsTo_twoFlagFramesOrthogonal_of_isometry
import Theorems.hex_24.hex_8c.Thm_PositivityTheory_Xgp_c_sqsys_norm_pt
import Theorems.hex_25.hex_17.Thm_PositivityTheory_Xgp_c_sqsys_pot_pull
import Theorems.hex_85.hex_23.Thm_PositivityTheory_Xgp_c_sqsys_varpi_eq
import Theorems.hex_f4.hex_13.Thm_PositivityTheory_Xgp_t_c_swap
import Theorems.hex_d5.hex_1e.Thm_PositivityTheory_Xgp_t_c_w_arith
import Theorems.hex_cd.hex_43.Thm_PositivityTheory_Xgp_t_c_w_sec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq PositivityTheory.Xgp.c_sqsys GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
theorem solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (CR : CovReal FA Cv), IsArithVar (mCoordIdeal y) (d + 2) → ∀ (τ : Ψ) (a b : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → Nonempty (SqSys CR.Re (τ, a) (xiCoef τ a)) := by
  intro hI K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA K' _ ι' _ Φ' _ y' M' Cv CR hy τ a b hb hab
  have hy' : IsArithVar (mCoordIdeal y') (d + 2) := CR.Re.arith
  obtain ⟨k₀, ca, cb, hk, hca, hcb, -, -, -⟩ := PositivityTheory.Xgp.t_c_swap K ι Φ y Ψ N j M τ a b hb hab
  obtain ⟨k₀', ca', cb', hk', hca', hcb', -, hxi', hdy'⟩ := PositivityTheory.Xgp.t_c_swap K' ι' Φ' y' Ψ N j M' τ a b hb hab
  obtain rfl : ca = ca' := Fin.ext (hca.trans hca'.symm)
  obtain rfl : cb = cb' := Fin.ext (hcb.trans hcb'.symm)
  have S : Sw M τ a b k₀ ca cb := ⟨hb, hab, hk, hca, hcb, PositivityTheory.Xgp.t_c_w_arith⟩
  have S' : Sw M' τ a b k₀' ca cb := ⟨hb, hab, hk', hca, hcb, PositivityTheory.Xgp.t_c_w_arith⟩
  obtain ⟨Q, RW, e, he, hde, hq0, hq1, -, hnorm⟩ :=
    GlobalTheory.T.flag_adjacent_swap_square_system hI K ι Φ y Ψ N j M n d BM FA τ a b k₀ ca cb hb hab hk hca hcb hy
  obtain ⟨g, h, dg, dh, hg, hh, hgn, hhn, hdeg, hq, hdiv⟩ :=
    PositivityTheory.Xgp.t_c_w_sec K' ι' Φ' y' Ψ N j M' d τ a b k₀' ca cb hb hab hk' hca hcb hy'
  have LC := PositivityTheory.Xgp.c_algsq.lc K' ι' Φ' y' Ψ N j M' d τ a b k₀' ca cb hb hab hk' hca hcb hy' g h dg dh hg hh hdeg hq
  obtain ⟨J, R', γ, br, hγ, hdegW, hrel⟩ := mapsTo_twoFlagFramesOrthogonal_of_isometry hI.2.1.1 Cv S S' hy hy' Q.SW.A RW e he hde
  have hxi : ∑ p, xiCoef τ a p * (CR.Re.ref p).a k₀' = -2 := by simpa only [CR.ref_deg] using hxi'
  have hdeg₁ : ∀ o : Option K', (dg o : ℤ) - dh o = o.elim 1 fun k => -(combLine CR.Re.ref (xiCoef τ a)).a k -
      (if M'.blk (τ, a) = some k then 1 else 0) := by simpa only [combLine_a, CR.ref_deg] using hdeg
  have hdeg₂ : ∀ o : Option K', (dg o : ℤ) - dh o =
      o.elim 1 fun k => -(∑ p, xiCoef τ a p * (CR.Re.ref p).a k) - if k₀' = k then 1 else 0 := by
    simpa only [combLine_a, hk', Option.some.injEq] using hdeg₁
  have hv₀ := Pts.isBlockMap_v₀ (ι := ι') k₀'
  have hv₁ := isBlockMap_v₁ (ι := ι') k₀'
  have hsurj := (GlobalTheory.T.flag_analytic_projection_bijective K ι Φ y Ψ N j M n d BM FA).2
  have o₀ : ∀ x x₀, FA.Re.π x₀ = Q.q 0 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x)) := hq0
  have o₁ : ∀ x x₀, FA.Re.π x₀ = Q.q 1 (e x) → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x)) := by
    intro x x₀ hx
    obtain ⟨z₁, h1, h2, h3⟩ := hq1 x x₀ hx
    have : z₁ = sndPt k₀ (RW.lift x x) := by
      funext ⟨k, m⟩
      by_cases ek : k = k₀
      · subst ek
        rw [h3, Pts.snd_self]
      · rw [h2 ⟨k, m⟩ ek, Pts.snd_fst_ne ek]
        rfl
    exact this ▸ h1
  choose g₀ hg₀ using fun x => hsurj (Q.q 0 (e (γ x)))
  choose g₁ hg₁ using fun x => hsurj (Q.q 1 (e (γ x)))
  have i₀ : ∀ x, IsImg Cv (fstPt k₀' (R'.lift x x)) (FA.Re.R.lift (g₀ x) (g₀ x)) := fun x =>
    (hrel x).1.orbit (Cj.sameOrbit_refl _) (o₀ _ _ (hg₀ x))
  have i₁ : ∀ x, IsImg Cv (sndPt k₀' (R'.lift x x)) (FA.Re.R.lift (g₁ x) (g₁ x)) := fun x =>
    (hrel x).2.orbit (Cj.sameOrbit_refl _) (o₁ _ _ (hg₁ x))
  have mem : ∀ x, R'.lift x x ∈ mcPts _ := fun x => R'.mem x x (R'.mem_U x)
  have m₀ := fun x => fst_mem (mem x)
  have m₁ := fun x => S'.snd_mem hy' (mem x)
  have w₀ : ∀ x, CR.ϖ (fstPt k₀' (R'.lift x x)) = Q.q 0 (e (γ x)) := fun x =>
    (varpi_eq CR hy hy' (m₀ x) (i₀ x)).trans (hg₀ x)
  have w₁ : ∀ x, CR.ϖ (sndPt k₀' (R'.lift x x)) = Q.q 1 (e (γ x)) := fun x =>
    (varpi_eq CR hy hy' (m₁ x) (i₁ x)).trans (hg₁ x)
  have hπ : HoloMap R'.A Q.SW.A (e ∘ γ) := holoMap_comp hγ he
  let ReW : Realis Q.SW (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)) :=
    { arith := S'.arith hy'
      J := J
      R := R'
      π := e ∘ γ
      holo := hπ
      deg := CR.Re.deg
      deg_pos := CR.Re.deg_pos
      br := br
      degree := by rw [CR.deg_eq]; exact hdegW
      ref := fun o => o.elim (pullHerm hv₁ (CR.Re.ref (τ, a))) fun p => pullHerm hv₀ (CR.Re.ref p)
      ref_smooth := fun o => by
        cases o with
        | none =>
          exact SqFirst.isSmoothHerm_of_pull hv₁ (CR.Re.ref_smooth _)
            (isPullHerm_pullHerm hv₁ _)
        | some p =>
          exact SqFirst.isSmoothHerm_of_pull hv₀ (CR.Re.ref_smooth _)
            (isPullHerm_pullHerm hv₀ _)
      ref_pot := fun o x _ => by
        cases o with
        | none =>
          have L1 := pot_pull CR hy hy' R' hv₁ (fun z hz => S'.snd_mem hy' hz) g₁ i₁ (τ, a) x
          have L2 := LocRe.comp hπ (show LocRe Q.SW.A ((e ∘ γ) x) _ from Q.th1 _ trivial)
          simp only [hg₁] at L1
          exact (L1.sub L2).congr isOpen_univ trivial fun u _ => by
            show _ - _ = _ - _ - (_ - _)
            exact (sub_sub_sub_cancel_right _ _ _).symm
        | some p =>
          have L1 := pot_pull CR hy hy' R' hv₀ (fun z hz => fst_mem hz) g₀ i₀ p x
          have L2 := LocRe.comp hπ (show LocRe Q.SW.A ((e ∘ γ) x) _ from Q.th0 p _ trivial)
          simp only [hg₀] at L1
          exact (L1.sub L2).congr isOpen_univ trivial fun u _ => by
            show _ - _ = _ - _ - (_ - _)
            exact (sub_sub_sub_cancel_right _ _ _).symm
      line := fun o t => o.elim (pullHerm hv₁ (CR.Re.line (τ, a) t)) fun p => pullHerm hv₀ (CR.Re.line p t)
      line_deg := fun o t => by
        cases o with
        | none => exact congrArg (pullDeg _) (CR.Re.line_deg _ t)
        | some p => exact congrArg (pullDeg _) (CR.Re.line_deg _ t)
      line_smooth := fun o t h0 h1 => by
        cases o with
        | none =>
          exact SqFirst.isSmoothHerm_of_pull hv₁ (CR.Re.line_smooth _ t h0 (h1.trans Q.t₀_le))
            (isPullHerm_pullHerm hv₁ _)
        | some p =>
          exact SqFirst.isSmoothHerm_of_pull hv₀ (CR.Re.line_smooth _ t h0 (h1.trans Q.t₀_le))
            (isPullHerm_pullHerm hv₀ _)
      line_eq := fun o t h0 h1 x => by
        cases o with
        | none =>
          have := CR.line_pt (τ, a) t h0 (h1.trans Q.t₀_le) _ (m₁ x)
          rw [w₁] at this
          rw [Q.phase_none_eq_comp_second_projection]
          exact this
        | some p =>
          have := CR.line_pt p t h0 (h1.trans Q.t₀_le) _ (m₀ x)
          rw [w₀] at this
          rw [Q.phase_some_eq_comp_first_projection]
          exact this }
  refine ⟨⟨k₀', Q, mkAlg M' hb hab hk' hca hcb hy' _ hxi g h dg dh hg hh hgn hhn hdeg₁ hdiv, ReW, rfl, ?_,
    fun p t => isPullHerm_pullHerm hv₀ _, fun t => isPullHerm_pullHerm hv₁ _,
    {x | eval (R'.lift x x) (map (Int.castRingHom ℂ) (g * h)) = 0}, ?_, ?_⟩⟩
  · intro p hp t
    refine ⟨by rw [CR.Re.line_deg, CR.ref_deg]; exact hdy' p hp, fun z z' hzz => CR.step p t z z' ?_ ?_⟩
    · exact funext fun q => hzz _ fun e => q.1.2 (τ, a) (hk'.trans (congrArg some e.symm))
    · exact fun k hk m => hzz _ fun e => hp (M'.blk_inj _ _ k hk (hk'.trans (congrArg some e.symm)))
  · exact HilbertSamuel.AnResNullForm.proof HilbertSamuel.NonvanishingDense.full _ _ _ _ _ R'.toAnRes (g * h) _
      (S'.arith hy') (CovMap.isMultiHomog_mul hg hh) fun hm => ((S'.arith hy').2.1.1.mem_or_mem hm).elim hgn hhn
  · intro t h0 h1 x hx
    have hx' : eval (R'.lift x x) (map (Int.castRingHom ℂ) g) * eval (R'.lift x x) (map (Int.castRingHom ℂ) h) ≠ 0 := by
      rw [← map_mul, ← map_mul]; exact hx
    have g0 := left_ne_zero_of_mul hx'
    have h0' := right_ne_zero_of_mul hx'
    obtain ⟨z₀, z₁, F, hm, s, hF, hG, oz₀, oz₁, hmb, hmd, hs, ex₀, ex₁, heq⟩ := norm_pt CR S' hy' hg hh hxi hdeg₂ LC
      (mem x) g0 h0' (fst_mem (RW.mem _ _ (RW.mem_U (γ x)))) (S.snd_mem hy (RW.mem _ _ (RW.mem_U (γ x))))
      (hrel x).1 (hrel x).2
    have hn : _ = normRhs M τ a F z₀ z₁ hm s := hnorm (γ x) z₀ z₁ F hm s hF hG
      (fun x₀ h => orbit_trans (o₀ _ _ h) (orbit_symm oz₀))
      (fun x₀ h => orbit_trans (o₁ _ _ h) (orbit_symm oz₁)) hmb hmd hs ex₀ ex₁
    show Real.log (‖eval (R'.lift x x) (map (Int.castRingHom ℂ) g)‖ / ‖eval (R'.lift x x) (map (Int.castRingHom ℂ) h)‖) +
      (Real.log ((combLine (fun p => CR.Re.line p t) (xiCoef τ a)).h (fstPt k₀' (R'.lift x x))) +
        Real.log ((combLine (fun p => CR.Re.line p t) (xiCoef τ a)).h (sndPt k₀' (R'.lift x x)))) / 2 =
      logNormSec Q.L' Q.v (e (γ x)) + Q.cst + (1 / 2) * ∑ p, (xiCoef τ a p : ℝ) *
        (FA.S.phT (some p) t (Q.q 0 (e (γ x))) + FA.S.phT (some p) t (Q.q 1 (e (γ x))))
    rw [hn, ← heq, lognorm, Real.log_div (norm_ne_zero_iff.2 g0) (norm_ne_zero_iff.2 h0'), log_comb _ _ (m₀ x).1,
      log_comb _ _ (m₁ x).1]
    simp only [fun p => CR.line_pt p t h0 (h1.trans Q.t₀_le) _ (m₀ x),
      fun p => CR.line_pt p t h0 (h1.trans Q.t₀_le) _ (m₁ x), w₀, w₁, mul_add, Finset.sum_add_distrib]
    ring
