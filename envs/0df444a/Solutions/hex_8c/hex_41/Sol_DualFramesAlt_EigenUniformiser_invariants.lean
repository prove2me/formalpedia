-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:06.125529+00:00
-- url     : https://prove2.me/submissions/36f05334-8a24-4abc-a91a-ef80a0ad6e39

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_c9.hex_9b.Thm_DualFramesAlt_EigenUniformiser_card_ne_zero
import Theorems.hex_1c.hex_a0.Thm_DualFramesAlt_EigenUniformiser_piPrime_invariant
import Theorems.hex_a3.hex_1c.Thm_DualFramesAlt_EigenUniformiser_coeff_one_eigen_uniformiser
import Theorems.hex_2d.hex_42.Thm_DualFramesAlt_EigenUniformiser_constantCoeff_eigen_uniformiser
import Theorems.hex_df.hex_ca.Thm_DualFramesAlt_EigenUniformiser_isUnit_coeff_one_eigen_uniformiser
import Theorems.hex_62.hex_d3.Thm_DualFramesAlt_EigenUniformiser_uniformiser_pow_card_subst
import Theorems.hex_42.hex_f8.Thm_DualFramesAlt_EigenUniformiser_invariant_subst_iff_card_dvd
import Theorems.hex_05.hex_5c.Thm_DualFramesAlt_EigenUniformiser_piPrime_eq
import Theorems.hex_22.hex_f7.Thm_DualFramesAlt_EigenUniformiser_dvd_of_coeff_subst_X_pow_ne_zero
import Theorems.hex_95.hex_35.Thm_DualFramesAlt_EigenUniformiser_existsUnique_sum_X_pow_mul_subst
import Theorems.hex_e3.hex_82.Thm_DualFramesAlt_EigenUniformiser_subst_X_pow_of_dvd
import Theorems.hex_aa.hex_c6.Thm_DualFramesAlt_EigenUniformiser_subst_eq_C_add
import Theorems.hex_87.hex_87.Thm_DualFramesAlt_EigenUniformiser_subst_injective
import Theorems.hex_ec.hex_a8.Thm_DualFramesAlt_EigenUniformiser_subst_subst_substInv
import Theorems.hex_30.hex_69.Thm_DualFramesAlt_EigenUniformiser_subst_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (D : Data O Δ) (hs : IsUnit (Fintype.card Δ : O)) :
    (∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) ↔
        ∃ g : PowerSeries O, f = PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) g) ∧
    (∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) ↔
        ∃ g : PowerSeries O, f = PowerSeries.subst (piPrime D) g) ∧
    (∀ f : PowerSeries O, ∃! a : Fin (Fintype.card Δ) → PowerSeries O,
        f = ∑ j : Fin (Fintype.card Δ), pi1 D hs ^ (j : ℕ) * PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) (a j)) ∧
    (∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) → constantCoeff f = 0 →
        ∃ g : PowerSeries O, (∀ δ, D.ρ δ g = g) ∧ f = piPrime D * g) := by
  have hs0 : Fintype.card Δ ≠ 0 := card_ne_zero
  have hp0 := constantCoeff_eigen_uniformiser D hs
  have hp1 := isUnit_coeff_one_eigen_uniformiser D hs
  have hps0 : constantCoeff (pi1 D hs ^ Fintype.card Δ) = 0 := by
    rw [map_pow, hp0, zero_pow hs0]
  have hps := HasSubst.of_constantCoeff_zero' hps0
  have part1 : ∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) ↔
      ∃ g : PowerSeries O, f = PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) g := by
    intro f
    obtain ⟨g, rfl⟩ := subst_surjective hp0 hp1 f
    rw [invariant_subst_iff_card_dvd D hs g]
    constructor
    · intro H
      exact ⟨_, by rw [← uniformiser_pow_card_subst D hs, ← subst_X_pow_of_dvd hs0 g H]⟩
    · rintro ⟨h, hh⟩ k hk
      rw [← uniformiser_pow_card_subst D hs] at hh
      rw [subst_injective hp0 hp1 hh] at hk
      exact dvd_of_coeff_subst_X_pow_ne_zero hs0 h k hk
  have hpp0 : constantCoeff (piPrime D) = 0 := by
    obtain ⟨v', -, hv', -⟩ := piPrime_eq D
    rw [hv', map_mul, map_pow, constantCoeff_X, zero_pow hs0, zero_mul]
  obtain ⟨P0, hP0⟩ := (part1 (piPrime D)).mp (piPrime_invariant D)
  have hP0c : constantCoeff P0 = 0 := by
    have e := congrArg constantCoeff hP0
    rw [subst_eq_C_add hps0, map_add, map_mul, hps0, zero_mul, add_zero, constantCoeff_C,
      hpp0] at e
    exact e.symm
  have hP0u : IsUnit (coeff 1 P0) := by
    obtain ⟨v', -, hv', hv'0⟩ := piPrime_eq D
    obtain ⟨w, hw⟩ : X ∣ pi1 D hs := X_dvd_iff.mpr hp0
    have hw0 : constantCoeff w = 1 := by
      have e := coeff_one_eigen_uniformiser D hs
      rwa [hw, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
        coeff_zero_eq_constantCoeff_apply] at e
    have e := hP0
    rw [subst_eq_C_add hps0, hP0c, map_zero, zero_add, subst_eq_C_add hps0, hv', hw] at e
    have e2 := congrArg (coeff (Fintype.card Δ)) e
    rw [mul_pow, mul_assoc (X ^ Fintype.card Δ)] at e2
    simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_pow, hv'0, hw0, constantCoeff_X,
      zero_pow hs0, one_pow, one_mul, zero_mul, add_zero, constantCoeff_C] at e2
    have e3 : constantCoeff (mk fun n => coeff (n + 1) P0) = coeff 1 P0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    rw [← e3, ← e2, ← Units.coe_prod]
    exact Units.isUnit _
  have hP0s : HasSubst P0 := HasSubst.of_constantCoeff_zero' hP0c
  have part2 : ∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) ↔
      ∃ g : PowerSeries O, f = PowerSeries.subst (piPrime D) g := by
    intro f
    rw [part1 f]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨PowerSeries.subst (substInvOfIsUnit P0 hP0u) g, ?_⟩
      rw [hP0, ← subst_comp_subst_apply hP0s hps, subst_subst_substInv hP0c hP0u]
    · rintro ⟨g, rfl⟩
      exact ⟨PowerSeries.subst P0 g, by rw [hP0, subst_comp_subst_apply hP0s hps]⟩
  have part3 : ∀ f : PowerSeries O, ∃! a : Fin (Fintype.card Δ) → PowerSeries O,
      f = ∑ j : Fin (Fintype.card Δ),
        pi1 D hs ^ (j : ℕ) * PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) (a j) := by
    intro f
    have hp := HasSubst.of_constantCoeff_zero' hp0
    have hE : ∀ a : Fin (Fintype.card Δ) → PowerSeries O,
        ∑ j : Fin (Fintype.card Δ),
          pi1 D hs ^ (j : ℕ) * PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) (a j) =
        PowerSeries.subst (pi1 D hs) (∑ j : Fin (Fintype.card Δ),
          X ^ (j : ℕ) * PowerSeries.subst (X ^ Fintype.card Δ : PowerSeries O) (a j)) := by
      intro a
      rw [← coe_substAlgHom hp, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, coe_substAlgHom, subst_X hp, uniformiser_pow_card_subst]
    obtain ⟨g, rfl⟩ := subst_surjective hp0 hp1 f
    obtain ⟨a, ha, hu⟩ := existsUnique_sum_X_pow_mul_subst hs0 g
    refine ⟨a, ?_, fun b hb => hu b ?_⟩
    · dsimp only
      rw [hE, ← ha]
    · dsimp only at hb ⊢
      rw [hE] at hb
      exact subst_injective hp0 hp1 hb
  have part4 : ∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) → constantCoeff f = 0 →
      ∃ g : PowerSeries O, (∀ δ, D.ρ δ g = g) ∧ f = piPrime D * g := by
    intro f hf hf0
    obtain ⟨h, rfl⟩ := (part2 f).mp hf
    refine ⟨PowerSeries.subst (piPrime D) (mk fun n => coeff (n + 1) h), (part2 _).mpr ⟨_, rfl⟩,
      ?_⟩
    have e := subst_eq_C_add hpp0 h
    have e0 := congrArg constantCoeff e
    rw [hf0, map_add, map_mul, hpp0, zero_mul, add_zero, constantCoeff_C] at e0
    rw [e, ← e0, map_zero, zero_add]
  exact ⟨part1, part2, part3, part4⟩
end DualFramesAlt.EigenUniformiser
