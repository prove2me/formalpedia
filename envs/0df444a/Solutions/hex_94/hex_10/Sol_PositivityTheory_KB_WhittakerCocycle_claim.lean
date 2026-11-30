-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:35:41.769383+00:00
-- url     : https://prove2.me/submissions/9e5eb662-5516-463a-92f1-6844b1c03481

import Definitions.hex_33.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PSmooth
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp
import Theorems.hex_51.hex_81.Thm_PositivityTheory_KB_WhittakerCocycle_diffAt_of
import Theorems.hex_e5.hex_47.Thm_PositivityTheory_KB_WhittakerCocycle_psi_contDiffOn
import Theorems.hex_fc.hex_61.Thm_PositivityTheory_KB_WhittakerCocycle_nr_fderiv
import Theorems.hex_da.hex_7c.Thm_PositivityTheory_KB_WhittakerCocycle_nr_mul
import Theorems.hex_51.hex_16.Thm_PositivityTheory_KB_WhittakerCocycle_nr_exists
import Theorems.hex_59.hex_da.Thm_PositivityTheory_KB_WhittakerCocycle_c_bdd
import Theorems.hex_b7.hex_1e.Thm_PositivityTheory_KB_WhittakerCocycle_alt_smulRight_comp
import Theorems.hex_4e.hex_20.Thm_PositivityTheory_KB_WhittakerCocycle_sum_compCLM
import Theorems.hex_fe.hex_b7.Thm_PositivityTheory_KB_WhittakerCocycle_nr_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {U : Set V} {A : Γ →* (V →L[ℝ] V)} {φ : V → ℝ} (hL : PLoc U A φ)
    (hS : PSmooth U A φ) (hCl : PClosed U A φ) (H : Hyp U A φ) {O : Set Γ} (hO : O.Finite)
    (hOv : ∀ γ, ∀ h : U, h ∈ closure {x : U | φ x ≠ 0} → ∀ hm : A γ⁻¹ h ∈ U,
      (⟨A γ⁻¹ h, hm⟩ : U) ∈ closure {x : U | φ x ≠ 0} → γ ∈ O)
    {k : ℕ} (c : (Fin (k + 2) → Γ) → ℝ) (hc : Coc c) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h ∈ U, ∀ (T : V →L[ℝ] V) (M : ℝ), 0 ≤ M →
      (∀ γ, ‖(fderiv ℝ (psi A φ γ) h).comp T‖ ≤ M) → ∀ σ : ℕ → Γ, (∀ n, Nr U A φ h (σ n)) →
      ‖(eta A φ c j σ h).compContinuousLinearMap T‖ ≤ C * M ^ j := by
  classical
  obtain ⟨C0, hC0, hC0b⟩ := c_bdd hO c
  induction j with
  | zero =>
    refine ⟨C0, hC0, fun h hh T M hM hT σ hσ => ?_⟩
    have e : (eta A φ c 0 σ h).compContinuousLinearMap T
        = ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (c fun i => σ i) := by
      rw [eta.eq_1]
      ext m
      simp
    rw [e, ContinuousAlternatingMap.norm_constOfIsEmpty, pow_zero, mul_one, Real.norm_eq_abs]
    rw [← hc.inv (σ 0)⁻¹ (fun i => σ i)]
    exact hC0b _ (fun i => nr_mul hOv (hσ 0) (hσ i))
  | succ j ih =>
    obtain ⟨Cj, hCj, hCjb⟩ := ih
    refine ⟨(hO.toFinset.card : ℝ) * (((j : ℝ) + 1) * Cj),
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hCj),
      fun h hh T M hM hT σ hσ => ?_⟩
    obtain ⟨s, W, hW, hWU, hs⟩ := hL H h hh
    have hloc : Kf A φ (eta A φ c j) σ =ᶠ[𝓝 h]
        fun x => ∑ γ ∈ s, psi A φ γ x • eta A φ c j (cons γ σ) x := by
      filter_upwards [hW] with x hx
      show ∑ᶠ γ, psi A φ γ x • eta A φ c j (cons γ σ) x = _
      apply finsum_eq_sum_of_support_subset
      intro γ hγ
      by_contra hγs
      exact (Function.mem_support.mp hγ) (by simp [hs γ hγs x hx])
    have hdψ : ∀ γ, DifferentiableAt ℝ (psi A φ γ) h :=
      fun γ => diffAt_of H.isOpen (psi_contDiffOn H γ) hh
    have hdη : ∀ γ, DifferentiableAt ℝ (eta A φ c j (cons γ σ)) h :=
      fun γ => diffAt_of H.isOpen (hS H k c j (cons γ σ)).1 hh
    have hder : fderiv ℝ (Kf A φ (eta A φ c j) σ) h = ∑ γ ∈ s,
        (psi A φ γ h • fderiv ℝ (eta A φ c j (cons γ σ)) h
          + (fderiv ℝ (psi A φ γ) h).smulRight (eta A φ c j (cons γ σ) h)) := by
      rw [hloc.fderiv_eq, fderiv_fun_sum (A := fun γ x => psi A φ γ x • eta A φ c j (cons γ σ) x)
        (fun γ _ => by exact (hdψ γ).smul (hdη γ))]
      refine Finset.sum_congr rfl fun γ _ => ?_
      exact fderiv_fun_smul (hdψ γ) (hdη γ)
    have heta : eta A φ c (j + 1) σ h = ∑ γ ∈ s, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (psi A φ γ) h).smulRight (eta A φ c j (cons γ σ) h)) := by
      rw [show eta A φ c (j + 1) σ = extDeriv (Kf A φ (eta A φ c j) σ) from eta.eq_2 A φ c σ j]
      show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (Kf A φ (eta A φ c j) σ) h) = _
      rw [hder, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_add, map_smul, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
        ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
      have hz : ContinuousAlternatingMap.alternatizeUncurryFin
          (fderiv ℝ (eta A φ c j (cons γ σ)) h) = 0 := hCl H k c j (cons γ σ) h hh
      rw [hz, smul_zero, zero_add]
    obtain ⟨γ0, hγ0⟩ := nr_exists H hh
    have hcard : (s.filter (Nr U A φ h)).card ≤ hO.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun γ => γ0⁻¹ * γ)
      · intro γ hγ
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_coe] at hγ
        simp only [Finset.coe_filter, Set.Finite.coe_toFinset, Set.Finite.mem_toFinset, Finset.mem_coe]
        exact nr_mul hOv hγ0 hγ.2
      · intro a _ b _ hab
        exact mul_left_cancel hab
    have hB : 0 ≤ ((j : ℝ) + 1) * (M * (Cj * M ^ j)) :=
      mul_nonneg (by positivity) (mul_nonneg hM (mul_nonneg hCj (pow_nonneg hM _)))
    have hterm : ∀ γ ∈ s, ‖ContinuousAlternatingMap.alternatizeUncurryFin
        (((fderiv ℝ (psi A φ γ) h).comp T).smulRight
          ((eta A φ c j (cons γ σ) h).compContinuousLinearMap T))‖
        ≤ if Nr U A φ h γ then ((j : ℝ) + 1) * (M * (Cj * M ^ j)) else 0 := by
      intro γ _
      split_ifs with hγ
      · refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hT γ) (hCjb h hh T M hM hT _ (nr_cons hγ hσ)) (norm_nonneg _) hM)
          (by positivity)
      · refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans (le_of_eq ?_)
        rw [ContinuousLinearMap.norm_smulRight_apply, nr_fderiv H hh hγ]
        simp
    rw [heta, sum_compCLM]
    simp only [alt_smulRight_comp]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    calc ((s.filter (Nr U A φ h)).card : ℝ) * (((j : ℝ) + 1) * (M * (Cj * M ^ j)))
        ≤ (hO.toFinset.card : ℝ) * (((j : ℝ) + 1) * (M * (Cj * M ^ j))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
      _ = (hO.toFinset.card : ℝ) * (((j : ℝ) + 1) * Cj) * M ^ (j + 1) := by ring
end PositivityTheory.KB.WhittakerCocycle
