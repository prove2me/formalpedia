-- Prove2me | solution 1 for PositivityTheory.Xgp.t_an_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:52.139887+00:00
-- url     : https://prove2.me/submissions/cd156694-95ca-4833-8f3a-275f6c167657

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_61.hex_63.Thm_PositivityTheory_Xgp_an_conj_smoothOn_pull
import Theorems.hex_a5.hex_ec.Thm_PositivityTheory_Xgp_an_conj_isPotential_pull
import Theorems.hex_6f.hex_f8.Thm_PositivityTheory_Xgp_an_conj_isPsh_pull
import Theorems.hex_b7.hex_e4.Thm_PositivityTheory_Xgp_an_conj_isPsh_of_same
import Theorems.hex_93.hex_67.Thm_PositivityTheory_Xgp_an_conj_regular_family_pullback_involution
import Theorems.hex_b6.hex_01.Thm_PositivityTheory_Xgp_an_conj_regular_family_average
import Theorems.hex_a4.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Giv_epsT_eq_mul
import Theorems.hex_65.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isOpen_compl_bdry
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_pull
import Theorems.hex_9d.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isRegFamily_mono
import Theorems.hex_48.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_loglog_quot_nonneg
import Theorems.hex_47.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smoothOn_pull
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Θ : LocPot X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X), IsPotential A L → IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) → IsPotential A Θ → IsPosPot A Θ → ∀ (c : X → X), Continuous c → (∀ x, c (c x) = x) → (∀ j k, AnalyticOnNhd ℂ (fun z => star (A.chart k (c ((A.chart j).symm z)))) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (c ⁻¹' (A.chart k).source))) → (∀ y, c y ∈ bdry s ↔ y ∈ bdry s) → (∀ y, rW L s (c y) = rW L s y) → ∀ (th : LocPot X) (ph : X → ℝ) (phT : ℝ → X → ℝ) (C t₀ : ℝ), IsPotential A th → (∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ G : X → ℂ, A.HoloOn V G ∧ ∀ y ∈ V, th.φ (c x) (c y) - th.φ x y = (G y).re) → (∀ y ∉ bdry s, ph (c y) = ph y) → IsRegFamily A Θ L s th ph phT C t₀ → IsRegFamilyC2 A s ph phT → ∃ C' t₀' : ℝ, IsRegFamily A Θ L s th ph (fun t y => (phT t y + phT t (c y)) / 2) C' t₀' ∧ IsRegFamilyC2 A s ph fun t y => (phT t y + phT t (c y)) / 2 := by
  intro e X _ _ _ A Θ L s nb m W hL hs hsnc hs0 hΘ hΘp c hc hcc ha hb hr th ph phT C t₀ hth hG hph hF hC2
  have hΘpsh : IsPsh A Θ := TailBoundAlt.isPsh_of_isPosPot A Θ hΘp
  have hΘpb : IsPotential A (Θ.pullback c hc) := PositivityTheory.Xgp.an_conj.isPotential_pull hc ha hΘ
  obtain ⟨K, hK0, -, hKpsh⟩ := TailBoundAlt.exists_psh_chern_bound A Θ (Θ.pullback c hc) hΘ hΘp hΘpb
  have ht₀ : 0 < t₀ := hF.1
  have hU : IsOpen (bdry s)ᶜ := GlobalTheory.CompanionTheory.Ar.Giv.isOpen_compl_bdry hs
  set M : ℝ := max 1 K with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMK : K ≤ M := le_max_right _ _
  set C' : ℝ := |C| * M with hC'
  set t₁ : ℝ := min t₀ (Real.exp (-Real.exp 1)) with ht₁
  have ht₁0 : 0 < t₁ := lt_min ht₀ (Real.exp_pos _)
  have ht₁t₀ : t₁ ≤ t₀ := min_le_left _ _
  have ht₁e : t₁ ≤ Real.exp (-Real.exp 1) := min_le_right _ _
  have hCC' : |C| ≤ C' := le_mul_of_one_le_right (abs_nonneg C) hM1
  have F1 := GlobalTheory.CompanionTheory.Ar.Giv.isRegFamily_mono A Θ L s th ph phT C t₀ |C| t₁ hΘ hΘpsh hth hs0 hF le_rfl ht₁0 ht₁t₀ ht₁e
  have F2 := GlobalTheory.CompanionTheory.Ar.Giv.isRegFamily_mono A Θ L s th ph phT C t₀ C' t₁ hΘ hΘpsh hth hs0 hF hCC' ht₁0 ht₁t₀ ht₁e
  have hsmc : ∀ u : X → ℝ, A.Smooth u → A.Smooth (u ∘ c) := fun u hu => by
    have := PositivityTheory.Xgp.an_conj.smoothOn_pull hc ha isOpen_univ hu
    rwa [Set.preimage_univ] at this
  have hnb : ∀ y ∉ bdry s, c y ∉ bdry s := fun y hy h => hy ((hb y).1 h)
  refine ⟨C', t₁, ?_, ?_⟩
  · obtain ⟨-, -, F1⟩ := F1
    obtain ⟨h1, h2, F2⟩ := F2
    refine ⟨h1, h2, fun t ht htt => ?_⟩
    obtain ⟨a1, a2, a3, a4, -, a6, a7, a8⟩ := F2 t ht htt
    obtain ⟨b1, -, -, -, b5, -⟩ := F1 t ht htt
    have hsm : A.Smooth fun y => (phT t y + phT t (c y)) / 2 := fun j =>
      ((a1 j).add (hsmc _ a1 j)).div_const 2
    refine ⟨hsm, fun y => ?_, fun y hy => ?_, fun y => ?_, ?_, fun y hy hyr => ?_, fun y hy => ?_,
      fun t' h1 h2 y => ?_⟩
    · linarith [a2 y, a2 (c y)]
    · linarith [a3 y hy, a3 (c y) (hnb y hy), hph y hy]
    · linarith [a4 y, a4 (c y)]
    · set ε : ℝ := epsT |C| t with hε
      have hq := GlobalTheory.CompanionTheory.Ar.Giv.loglog_quot_nonneg ht (htt.trans ht₁e)
      have hε0 : 0 ≤ ε := by
        rw [hε, GlobalTheory.CompanionTheory.Ar.Giv.epsT_eq_mul]; exact mul_nonneg (abs_nonneg C) hq
      have hε' : epsT C' t = M * ε := by
        rw [hε, epsT, epsT, hC']; ring
      have hεK : 0 ≤ M * ε - (K + 1) * ε / 2 := by nlinarith
      have hP0 : IsPotential A (th + LocPot.ofFun (phT t) + Θ.rsmul ε) :=
        isPotentialAdd A _ _ (isPotentialAdd A _ _ hth (isPotential_ofFun A _ b1))
          (isPotentialRsmul A ε Θ hΘ)
      have hD : IsPotential A (Θ.rsmul K + (Θ.pullback c hc).rsmul (-1)) :=
        isPotentialAdd A _ _ (isPotentialRsmul A K Θ hΘ) (isPotentialRsmul A (-1) _ hΘpb)
      have hS0 := PositivityTheory.Xgp.an_conj.isPotential_pull hc ha hP0
      have hS0p := PositivityTheory.Xgp.an_conj.isPsh_pull hc ha hP0 b5
      have hS00 := isPotentialAdd A _ _ hP0 hS0
      have hS1 := isPotentialRsmul A (1 / 2) _ hS00
      have hS1p := isPshRsmul A (1 / 2) _ (by norm_num) hS00 (isPshAdd A _ _ hP0 hS0 b5 hS0p)
      have hS2 := isPotentialRsmul A (ε / 2) _ hD
      have hS2p := isPshRsmul A (ε / 2) _ (by positivity) hD hKpsh
      have hS3 := isPotentialRsmul A (M * ε - (K + 1) * ε / 2) Θ hΘ
      have hS3p := isPshRsmul A (M * ε - (K + 1) * ε / 2) Θ hεK hΘ hΘpsh
      have hS := isPshAdd A _ _ (isPotentialAdd A _ _ hS1 hS2) hS3
        (isPshAdd A _ _ hS1 hS2 hS1p hS2p) hS3p
      have hT : IsPotential A (th + LocPot.ofFun (fun y => (phT t y + phT t (c y)) / 2) + Θ.rsmul (epsT C' t)) :=
        isPotentialAdd A _ _ (isPotentialAdd A _ _ hth (isPotential_ofFun A _ hsm)) (isPotentialRsmul A _ Θ hΘ)
      refine PositivityTheory.Xgp.an_conj.isPsh_of_same (isPotentialAdd A _ _ (isPotentialAdd A _ _ hS1 hS2) hS3) hT
        (fun x => ?_) hS
      obtain ⟨V, hV, hxV, G, hGh, hGe⟩ := hG x
      refine ⟨V, hV, hxV, G, hGh, fun y hy => ?_⟩
      show th.φ x y + (phT t y + phT t (c y)) / 2 + epsT C' t * Θ.φ x y =
        1 / 2 * ((th.φ x y + phT t y + ε * Θ.φ x y) + (th.φ (c x) (c y) + phT t (c y) + ε * Θ.φ (c x) (c y))) +
        ε / 2 * (K * Θ.φ x y + -1 * Θ.φ (c x) (c y)) + (M * ε - (K + 1) * ε / 2) * Θ.φ x y + -1 / 2 * (G y).re
      rw [hε', ← hGe y hy]
      ring
    · have := a6 (c y) (hnb y hy) (by rw [hr]; exact hyr)
      linarith [a6 y hy hyr, hph y hy]
    · have := a7 (c y) (hnb y hy)
      rw [hr] at this
      linarith [a7 y hy, hph y hy]
    · linarith [a8 t' h1 h2 y, a8 t' h1 h2 (c y)]
  · have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), A.Smooth (phT t) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀) fun t ht => (hF.2.2 t ht.1 ht.2).1
    exact PositivityTheory.Xgp.an_conj.regular_family_average (g := fun t => phT t ∘ c) hev (hev.mono fun t => hsmc _) hC2
      (PositivityTheory.Xgp.an_conj.regular_family_pullback_involution hc ha hU hb hph hev hC2)
end PositivityTheory.Xgp
