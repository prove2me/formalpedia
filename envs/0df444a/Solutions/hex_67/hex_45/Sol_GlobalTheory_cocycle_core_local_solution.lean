-- Prove2me | solution 1 for GlobalTheory.cocycle_core_local_solution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:40.583788+00:00
-- url     : https://prove2.me/submissions/5ecb441d-e06b-41f3-ad8b-f62e61d1c358

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_64.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBaseStatement
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansionStatement
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocalStatement
import Definitions.hex_c9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOneStatement
import Definitions.hex_7d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphicStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceSymmetricFamily
import Theorems.hex_4a.hex_06.Thm_GlobalTheory_CocycleCore_differentiable_ch
import Theorems.hex_2b.hex_b5.Thm_GlobalTheory_CocycleCore_ch_zero
import Theorems.hex_c1.hex_fb.Thm_GlobalTheory_CocycleCore_mem_cov
import Theorems.hex_7a.hex_b2.Thm_GlobalTheory_CocycleCore_differentiableOn_per
import Theorems.hex_c7.hex_f9.Thm_GlobalTheory_CocycleCore_kc_zero
import Theorems.hex_a1.hex_a4.Thm_GlobalTheory_FamilyFourier_ch_add
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_FamilyFourier_ch_single
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_Koecher_summable_exp_neg_mul_sum_abs
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_SCV_differentiableOn_tsum_of_locally_normal
import Theorems.hex_98.hex_b8.Thm_GlobalTheory_T_fourier_coefficient_exponential_decay_local
import Theorems.hex_a2.hex_bb.Thm_GlobalTheory_T_fourier_coefficient_holomorphic_in_base
import Theorems.hex_71.hex_56.Thm_GlobalTheory_T_period_character_uniformly_away_from_one
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_T_periodic_holomorphic_fourier_expansion
import Theorems.hex_cb.hex_a2.Thm_GlobalTheory_T_quasiperiodic_difference_holomorphic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
open GlobalTheory.CocycleCore
namespace GlobalTheory
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ h : Fin g → Pt E g → ℂ, (∀ k, DifferentiableOn ℂ (h k) (cov U g)) → (∀ k, ∀ P ∈ cov U g, ∀ i : Fin g, h k (P.1, P.2 + Pi.single i 1) = h k P) → (∀ k m, ∀ P ∈ cov U g, h k (transl τ (Pi.single (Sum.inl m) (1 : ℝ)) P) - h k P = h m (transl τ (Pi.single (Sum.inl k) (1 : ℝ)) P) - h m P) → ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ, DifferentiableOn ℂ K (cov V g) ∧ (∀ P ∈ cov V g, ∀ i : Fin g, K (P.1, P.2 + Pi.single i 1) = K P) ∧ ∃ c : Fin g → E → ℂ, (∀ k, DifferentiableOn ℂ (c k) V) ∧ ∀ k, ∀ P ∈ cov V g, h k P = K (transl τ (Pi.single (Sum.inl k) (1 : ℝ)) P) - K P + c k P.1 := by
  intro g E _ _ _ U τ hτ h hh hper hcoc b hb
  have hU : IsOpen U := hτ.1
  obtain ⟨V, hVo, hbV, hVU, δ, hδ, hrow⟩ := GlobalTheory.T.period_character_uniformly_away_from_one hτ b hb
  choose κ hκ using hrow
  have hcovV : IsOpen (cov V g) := hVo.prod isOpen_univ
  have hsub : cov V g ⊆ cov U g := fun P hP => mem_cov.2 (hVU (mem_cov.1 hP))

  have hne : ∀ n (hn : n ≠ 0), ∀ b ∈ V,
      ch n (per (τ b) (Pi.single (Sum.inl (κ n hn)) (1 : ℝ))) - 1 ≠ 0 := by
    intro n hn b hb h0
    have := hκ n hn b hb
    rw [h0, norm_zero] at this
    linarith

  have hrel : ∀ n, n ≠ 0 → ∀ m, ∀ b ∈ V,
      kc h τ κ n b * (ch n (per (τ b) (Pi.single (Sum.inl m) (1 : ℝ))) - 1) = coef (h m) n b := by
    intro n hn m b hb
    have key := GlobalTheory.T.quasiperiodic_difference_holomorphic (h (κ n hn)) (h m)
      (fun b => per (τ b) (Pi.single (Sum.inl (κ n hn)) (1 : ℝ)))
      (fun b => per (τ b) (Pi.single (Sum.inl m) (1 : ℝ))) hU (hh _) (hh _) (hper _) (hper _)
      (fun P hP => hcoc (κ n hn) m P hP) b (hVU hb) n
    simp only [kc, dif_neg hn]
    rw [div_mul_eq_mul_div, key, mul_div_assoc, div_self (hne n hn b hb), mul_one]

  have hkc : ∀ n, DifferentiableOn ℂ (kc h τ κ n) V := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have : kc h τ κ 0 = fun _ => 0 := funext fun b => kc_zero h τ κ b
      rw [this]
      exact differentiableOn_const _
    · have : kc h τ κ n = fun b => coef (h (κ n hn)) n b /
          (ch n (per (τ b) (Pi.single (Sum.inl (κ n hn)) (1 : ℝ))) - 1) := by
        funext b; simp only [kc, dif_neg hn]
      rw [this]
      simp only [div_eq_mul_inv]
      refine ((GlobalTheory.T.fourier_coefficient_holomorphic_in_base _ hU (hh _) n).mono hVU).mul (DifferentiableOn.inv ?_ (hne n hn))
      exact (((differentiable_ch n).comp_differentiableOn (differentiableOn_per hτ _)).mono hVU).sub
        (differentiableOn_const _)
  have hF : ∀ n, DifferentiableOn ℂ (fun P : Pt E g => kc h τ κ n P.1 * ch n P.2) (cov V g) := by
    intro n
    exact ((hkc n).comp differentiableOn_fst (fun P hP => mem_cov.1 hP)).mul
      ((differentiable_ch n).comp differentiable_snd).differentiableOn

  have hle : ∀ x ∈ cov V g, ∃ t ∈ nhds x, ∃ u : (Fin g → ℤ) → ℝ, Summable u ∧
      ∀ n, ∀ P ∈ t, ‖kc h τ κ n P.1 * ch n P.2‖ ≤ u n := by
    intro x hx
    have hx1 : x.1 ∈ U := hVU (mem_cov.1 hx)
    have hb := fun k => GlobalTheory.T.fourier_coefficient_exponential_decay_local (h k) hU (hh k) (hper k) x.1 hx1 x.2
    choose t ht C hC using hb
    refine ⟨cov V g ∩ ⋂ k, t k, Filter.inter_mem (hcovV.mem_nhds hx) (Filter.iInter_mem.2 ht),
      fun n => (∑ k, |C k|) * Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|)) / δ,
      ((GlobalTheory.Koecher.summable_exp_neg_mul_sum_abs (ι := Fin g) (by positivity : (0:ℝ) < 2 * π)).mul_left
        (∑ k, |C k|)).div_const δ, ?_⟩
    intro n P hP
    have hPV : P.1 ∈ V := mem_cov.1 hP.1
    by_cases hn : n = 0
    · subst hn
      rw [kc_zero, zero_mul, norm_zero]
      positivity
    · have heq : kc h τ κ n P.1 * ch n P.2 = coef (h (κ n hn)) n P.1 * ch n P.2 /
          (ch n (per (τ P.1) (Pi.single (Sum.inl (κ n hn)) (1 : ℝ))) - 1) := by
        simp only [kc, dif_neg hn]; ring
      rw [heq, norm_div]
      have h1 := hC (κ n hn) n P (Set.mem_iInter.1 hP.2 (κ n hn))
      have h2 : C (κ n hn) ≤ ∑ k, |C k| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
      have h3 := hκ n hn P.1 hPV
      have he : 0 ≤ Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|)) := (Real.exp_pos _).le
      show _ ≤ (∑ k, |C k|) * Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|)) / δ
      exact div_le_div₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_right h2 he)) hδ h3
  have hsumm : ∀ P ∈ cov V g, Summable (fun n => kc h τ κ n P.1 * ch n P.2) := by
    intro P hP
    obtain ⟨t, ht, u, hu, hbd⟩ := hle P hP
    exact Summable.of_norm_bounded hu (fun n => hbd n P (mem_of_mem_nhds ht))
  refine ⟨V, hVo, hbV, hVU, fun P => ∑' n, kc h τ κ n P.1 * ch n P.2,
    GlobalTheory.SCV.differentiableOn_tsum_of_locally_normal hcovV hF hle, ?_,
    fun k => coef (h k) 0, fun k => (GlobalTheory.T.fourier_coefficient_holomorphic_in_base _ hU (hh k) 0).mono hVU, ?_⟩
  ·
    intro P _ i
    refine tsum_congr fun n => ?_
    simp only [ch_add, ch_single, mul_one]
  ·
    intro m P hP
    have hP' : transl τ (Pi.single (Sum.inl m) (1 : ℝ)) P ∈ cov V g := mem_cov.2 (mem_cov.1 hP)
    have hG : HasSum (fun n => kc h τ κ n P.1 * ch n (P.2 + per (τ P.1) (Pi.single (Sum.inl m) (1 : ℝ)))
        - kc h τ κ n P.1 * ch n P.2) (h m P - coef (h m) 0 P.1) := by
      have h1 := (GlobalTheory.T.periodic_holomorphic_fourier_expansion (h m) hU (hh m) (hper m) P (hsub hP)).update 0 0
      have hfun : (fun n => kc h τ κ n P.1 * ch n (P.2 + per (τ P.1) (Pi.single (Sum.inl m) (1 : ℝ)))
          - kc h τ κ n P.1 * ch n P.2) = Function.update (fun n => coef (h m) n P.1 * ch n P.2) 0 0 := by
        funext n
        by_cases hn : n = 0
        · subst hn
          simp [kc_zero]
        · rw [Function.update_of_ne hn, ← hrel n hn m P.1 (mem_cov.1 hP), ch_add]
          ring
      have hval : h m P - coef (h m) 0 P.1 = 0 - (fun n => coef (h m) n P.1 * ch n P.2) 0 + h m P := by
        simp only [ch_zero]; ring
      rw [hfun, hval]
      exact h1
    have h2 : HasSum (fun n => kc h τ κ n P.1 * ch n (P.2 + per (τ P.1) (Pi.single (Sum.inl m) (1 : ℝ)))
        - kc h τ κ n P.1 * ch n P.2)
        ((∑' n, kc h τ κ n P.1 * ch n (P.2 + per (τ P.1) (Pi.single (Sum.inl m) (1 : ℝ)))) -
          ∑' n, kc h τ κ n P.1 * ch n P.2) :=
      (hsumm _ hP').hasSum.sub (hsumm _ hP).hasSum
    have := hG.unique h2
    show h m P = (∑' n, kc h τ κ n P.1 * ch n (P.2 + per (τ P.1) (Pi.single (Sum.inl m) (1 : ℝ)))) -
      (∑' n, kc h τ κ n P.1 * ch n P.2) + coef (h m) 0 P.1
    linear_combination this
end GlobalTheory
