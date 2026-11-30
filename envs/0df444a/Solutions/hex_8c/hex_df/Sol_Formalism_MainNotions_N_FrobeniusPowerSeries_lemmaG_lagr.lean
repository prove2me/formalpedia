-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.lemmaG_lagr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:43:20.823305+00:00
-- url     : https://prove2.me/submissions/c6d6616b-9611-4939-b0d9-42cab8158044

import Mathlib
import Definitions.hex_95.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulEqZeroOfAevalProd
import Theorems.hex_fd.hex_3a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_smul_eq_zero_of_aeval_prod
import Theorems.hex_c6.hex_97.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemmaG_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Polynomial
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) [Fact l.Prime] {O : Type*} [CommRing O] [IsDomain O]
    {V : Type*} [AddCommGroup V] [Module O V] (T : Module.End O V) (c : ℤ → O) (hl0 : (l : O) ≠ 0)
    (hc : ∀ j j' : ℤ, j ≠ j' → Associated (c j - c j') ((l : O) ^ padicValInt l (j - j')))
    (a S η b E : ℕ) (ha : 1 ≤ a) (hb : 2 * a + η + 1 ≤ b) (S₂ : Finset ℤ)
    (hS₂ : S₂ ⊆ Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a))
    (x : V)
    (h₁ : aeval T (∏ j ∈ Finset.range a, (X - C (c ((b : ℤ) - j)))) x = 0)
    (h₂ : aeval T (∏ m ∈ S₂, (X - C (c m))) x = 0)
    (hE : ⌊((3 * a + S + 2 * η : ℕ) - 2 : ℝ) / ((l : ℝ) - 1) + Real.logb l ((b : ℝ) + η - 1)⌋₊ ≤ E) :
    ((l : O) ^ E) • x = 0 := by
  have hS₁ : (Finset.range a).image (fun j : ℕ => (b : ℤ) - j) = Finset.Icc ((b : ℤ) - a + 1) b := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hy
      exact ⟨(b - y).toNat, by omega, by omega⟩
  have hprod : (∏ j ∈ Finset.range a, (X - C (c ((b : ℤ) - j)))) =
      ∏ m ∈ Finset.Icc ((b : ℤ) - a + 1) b, (X - C (c m)) := by
    rw [← hS₁, Finset.prod_image]
    intro i _ j _ hij
    have hij' : (b : ℤ) - i = (b : ℤ) - j := hij
    omega
  rw [hprod] at h₁
  refine smul_eq_zero_of_aeval_prod T (Finset.Icc ((b : ℤ) - a + 1) b) S₂ c ((l : O) ^ E) x ?_ ?_ h₁ h₂ ?_
  · rw [Finset.disjoint_left]
    intro y hy hy2
    have h := hS₂ hy2
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at h
    rw [Finset.mem_Icc] at hy
    omega
  · intro j _ j' _ hjj
    by_contra hne
    have h := hc j j' hne
    rw [hjj, sub_self] at h
    exact pow_ne_zero _ hl0 (h.eq_zero_iff.mp rfl)
  · intro m hm
    have hsum := lemmaG_exp l a S η b ha hb S₂ hS₂ m hm
    have hle : (∑ m' ∈ (Finset.Icc ((b : ℤ) - a + 1) b).erase m, padicValInt l (m - m')) +
        ∑ m' ∈ S₂, padicValInt l (m - m') ≤ E := le_trans (Nat.le_floor hsum) hE
    have hmS₂ : m ∉ S₂ := by
      intro h
      have h' := hS₂ h
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at h'
      rw [Finset.mem_Icc] at hm
      omega
    have hd1 : (∏ m' ∈ (Finset.Icc ((b : ℤ) - a + 1) b).erase m, (c m - c m')) ∣
        (l : O) ^ (∑ m' ∈ (Finset.Icc ((b : ℤ) - a + 1) b).erase m, padicValInt l (m - m')) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_dvd_prod_of_dvd
      intro m' hm'
      exact (hc m m' (Finset.ne_of_mem_erase hm').symm).dvd
    have hd2 : (∏ m' ∈ S₂, (c m - c m')) ∣ (l : O) ^ (∑ m' ∈ S₂, padicValInt l (m - m')) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_dvd_prod_of_dvd
      intro m' hm'
      exact (hc m m' (fun h => hmS₂ (h ▸ hm'))).dvd
    calc _ ∣ (l : O) ^ (∑ m' ∈ (Finset.Icc ((b : ℤ) - a + 1) b).erase m, padicValInt l (m - m')) *
          (l : O) ^ (∑ m' ∈ S₂, padicValInt l (m - m')) := mul_dvd_mul hd1 hd2
      _ = (l : O) ^ ((∑ m' ∈ (Finset.Icc ((b : ℤ) - a + 1) b).erase m, padicValInt l (m - m')) +
          ∑ m' ∈ S₂, padicValInt l (m - m')) := (pow_add _ _ _).symm
      _ ∣ (l : O) ^ E := pow_dvd_pow _ hle
end Formalism.MainNotions.N.FrobeniusPowerSeries
