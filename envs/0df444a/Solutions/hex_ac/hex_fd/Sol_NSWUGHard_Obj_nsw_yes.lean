-- Prove2me | solution 1 for NSWUGHard.Obj.nsw_yes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:34.457726+00:00
-- url     : https://prove2.me/submissions/0847e049-298b-4461-b4d6-6a521549ae8c

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Obj.NswYes_pf
open NSWUGHard NSWUGHard.Family2Instance

theorem bv_nonneg (I : Family2Instance) (hI : I.inst.Nonneg)
    (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) (u : Fin I.inst.n) :
    0 ≤ bundleValue I.inst.realVal X u := by
  unfold bundleValue
  apply Finset.sum_nonneg
  intro g _
  split_ifs
  · simp only [AddInstance.realVal]; exact_mod_cast hI u g
  · exact le_refl _

theorem bv_large (ε : ℚ) (I : Family2Instance) (hI : I.inst.Nonneg)
    (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) (u : Fin I.inst.n)
    (hu : u ∈ valuedLargeRecipients ε I X) :
    (1 / (ε : ℝ)) ≤ bundleValue I.inst.realVal X u := by
  simp only [valuedLargeRecipients, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨g, hXg, _, hv⟩ := hu
  unfold bundleValue
  have h1 : (1 / (ε : ℝ)) = (if X g = some u then I.inst.realVal u g else 0) := by
    rw [if_pos hXg]; simp only [AddInstance.realVal, hv]; push_cast; ring
  rw [h1]
  have hnn : ∀ g' ∈ Finset.univ, 0 ≤ (if X g' = some u then I.inst.realVal u g' else 0) := by
    intro g' _
    split_ifs
    · simp only [AddInstance.realVal]; exact_mod_cast hI u g'
    · exact le_refl _
  have key := Finset.single_le_sum hnn (Finset.mem_univ g)
  refine le_trans key (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro x _
  congr

end NSWUGHard.Obj.NswYes_pf

open NSWUGHard NSWUGHard.Family2Instance NSWUGHard.Obj.NswYes_pf in
theorem solution (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (I : Family2Instance)
    (h : fam2YesProp ε I) :
    ∃ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
      (1 / (ε : ℝ)) ^ ((2 : ℝ) / 3) * (3 * (1 - (ε : ℝ))) ^ ((1 : ℝ) / 3) *
          (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ nashWelfare I.inst.realVal X := by
  obtain ⟨hF, X, hcard, hrest⟩ := h
  refine ⟨X, ?_⟩
  have hn : 0 < I.inst.n := hF.1
  have hnn : I.inst.Nonneg := hF.2.1
  set V := valuedLargeRecipients ε I X
  have hεr0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hεr1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hnr : (0 : ℝ) < I.inst.n := by exact_mod_cast hn
  set a : ℝ := 1 / (ε : ℝ)
  set b : ℝ := 3 * (1 - (ε : ℝ)) / I.inst.n
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by
    have : 0 ≤ 1 - (ε : ℝ) := by linarith
    positivity
  have hprod : a ^ V.card * b ^ (I.inst.n - V.card) ≤ ∏ u, bundleValue I.inst.realVal X u := by
    have : (∏ u : Fin I.inst.n, (if u ∈ V then a else b)) = a ^ V.card * b ^ (I.inst.n - V.card) := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const]
      congr 2
      · simp [V]
      · rw [Finset.filter_not, Finset.card_sdiff]
        simp [V]
    rw [← this]
    apply Finset.prod_le_prod
    · intro u _; split_ifs <;> assumption
    · intro u _
      split_ifs with hu
      · exact bv_large ε I hnn X u hu
      · have := hrest u hu
        calc b = 3 / (I.inst.n : ℝ) * (1 - (ε : ℝ)) := by simp only [b]; ring
          _ ≤ _ := this
  have hV : 3 * V.card = 2 * I.inst.n := hcard
  have hk : (V.card : ℝ) / I.inst.n = 2 / 3 := by
    rw [div_eq_div_iff hnr.ne' (by norm_num)]
    have : (3 * V.card : ℝ) = 2 * I.inst.n := by exact_mod_cast hV
    linarith
  have hl : ((I.inst.n - V.card : ℕ) : ℝ) / I.inst.n = 1 / 3 := by
    have hle : V.card ≤ I.inst.n := by omega
    rw [Nat.cast_sub hle, div_eq_div_iff hnr.ne' (by norm_num)]
    have : (3 * V.card : ℝ) = 2 * I.inst.n := by exact_mod_cast hV
    linarith
  unfold nashWelfare
  simp only [Fintype.card_fin]
  calc a ^ ((2 : ℝ) / 3) * (3 * (1 - (ε : ℝ))) ^ ((1 : ℝ) / 3) * (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ))
      = (a ^ V.card * b ^ (I.inst.n - V.card)) ^ ((1 : ℝ) / I.inst.n) := by
        symm
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_natCast a, ← Real.rpow_natCast b, ← Real.rpow_mul ha, ← Real.rpow_mul hb]
        rw [show (V.card : ℝ) * (1 / I.inst.n) = V.card / I.inst.n by ring, hk]
        rw [show ((I.inst.n - V.card : ℕ) : ℝ) * (1 / I.inst.n) = ((I.inst.n - V.card : ℕ) : ℝ) / I.inst.n by ring, hl]
        have h1e : 0 ≤ 1 - (ε : ℝ) := by linarith
        simp only [b]
        rw [Real.div_rpow (by positivity) hnr.le, Real.rpow_neg hnr.le, div_eq_mul_inv]
        ring_nf
    _ ≤ (∏ u, bundleValue I.inst.realVal X u) ^ ((1 : ℝ) / I.inst.n) := by
        apply Real.rpow_le_rpow (by positivity) hprod (by positivity)
