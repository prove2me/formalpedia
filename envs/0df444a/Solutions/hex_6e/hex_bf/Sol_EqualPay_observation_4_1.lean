-- Prove2me | solution 1 for EqualPay.observation_4_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:21:38.418803+00:00
-- url     : https://prove2.me/submissions/2898435d-ea2c-4939-b8ec-40a36f514416

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

open EqualPay Finset

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.IsValid)
    (hatt : ∃ (α : Fin n → ℝ) (S : Finset (Fin m)), IsContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧
      I.principalUtil α S = I.OPTunc)
    (K : ℝ) (hK : 0 ≤ K) (α : Fin n → ℝ) (S : Finset (Fin m)) :
    (I.OPTeq ≤ K * I.principalUtil α S → I.OPTunc ≤ K * I.principalUtil α S) ∧
    (∀ γ : ℝ, 1 ≤ γ → I.OPTgammaEq γ ≤ K * I.principalUtil α S → I.OPTunc ≤ K * I.principalUtil α S) := by
  obtain ⟨β, T, hc, he, hn, hv⟩ := hatt
  have bound (b : Fin n → ℝ) (U : Finset (Fin m)) (hb : IsContract b) :
      I.principalUtil b U ≤ 1 := by
    have hu : 0 ≤ I.f U := by simpa only [hI.1.2.2] using hI.1.2.1 (empty_subset U)
    have hs := sum_nonneg (s := univ) (fun i _ => (hb i).1)
    unfold Instance.principalUtil
    nlinarith [mul_nonneg hs hu, hI.2 U]
  constructor
  · intro h
    apply le_trans _ h
    rw [← hv]
    apply le_csSup _ (show I.principalUtil β T ∈ {v | ∃ b U, IsContract b ∧ IsEqualPay b ∧
      I.IsNE b U ∧ v = I.principalUtil b U} from ⟨β, T, hc, he, hn, rfl⟩)
    exact ⟨1, by rintro v ⟨b, U, hb, _, _, rfl⟩; exact bound b U hb⟩
  · intro γ hγ h
    have hg : IsGammaEqualPay γ β := by
      intro i j hi hj _
      rw [he i j hi hj]
      exact le_mul_of_one_le_left (hc j).1 hγ
    apply le_trans _ h
    rw [← hv]
    apply le_csSup _ (show I.principalUtil β T ∈ {v | ∃ b U, IsContract b ∧ IsGammaEqualPay γ b ∧
      I.IsNE b U ∧ v = I.principalUtil b U} from ⟨β, T, hc, hg, hn, rfl⟩)
    exact ⟨1, by rintro v ⟨b, U, hb, _, _, rfl⟩; exact bound b U hb⟩
