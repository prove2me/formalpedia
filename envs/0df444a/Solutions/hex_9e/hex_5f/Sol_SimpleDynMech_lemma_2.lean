-- Prove2me | solution 1 for SimpleDynMech.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:02:52.139833+00:00
-- url     : https://prove2.me/submissions/5db80166-5fae-429f-9ef8-8efce4bdeebf

import Theorems.hex_88.hex_1a.Thm_SimpleDynMech_lemma_1
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
import Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential

open SimpleDynMech MeasureTheory Set Filter
private abbrev D := Icc (0 : ℝ) 1

private theorem truth {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    utility M t v = bidPayoff M t v v (utility M (t+1) v) := by
  unfold utility
  conv_lhs => rw [show m.T - t = (m.T - (t+1))+1 by omega, utilityAux]
  rw [show m.T - (m.T - (t+1) + 1) = t by omega]
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,hv,rfl⟩, fun _ ⟨b,hb,e⟩ => e ▸ hi t ht v hv b hb⟩

private theorem bid_le {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    bidPayoff M t v b (utility M (t+1) v) ≤ utility M t v := by
  rw [truth M hi ht hv]
  exact hi t ht v hv b hb

private theorem regular {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ) :
    ∀ x ∈ D, ∀ y ∈ D, x ≤ y →
      0 ≤ utility M t y - utility M t x ∧ utility M t y - utility M t x ≤ y-x := by
  by_cases ht : t < m.T
  · have hs := regular M hi (t+1)
    intro x hx y hy hxy
    obtain ⟨hlo,hhi⟩ := hs x hx y hy hxy
    have h₁ := bid_le M hi ht hy hx
    have h₂ := bid_le M hi ht hx hy
    have ex := truth M hi ht hx
    have ey := truth M hi ht hy
    unfold bidPayoff at *
    constructor
    · nlinarith only [h₁,ex,mul_nonneg (mul_nonneg (m.δ_pos t ht).le (M.r_mem t ht x hx).1) (sub_nonneg.mpr hxy),
        mul_nonneg (sub_nonneg.mpr (M.r_mem t ht x hx).2) hlo]
    · nlinarith only [h₂,ey,mul_nonneg (mul_nonneg (sub_nonneg.mpr (m.δ_le_one t ht)) (M.r_mem t ht y hy).1) (sub_nonneg.mpr hxy),
        mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr (M.r_mem t ht y hy).2)]
  · have he : utility M t = fun _ => 0 := by
      funext v
      simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
    rw [he]
    exact fun x _ y _ h => by simp [sub_nonneg.mpr h]
termination_by m.T - t

private theorem zeroU {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) (t : ℕ) :
    utility M t 0 = 0 := by
  by_cases h : t < m.T
  · rw [truth M hi h (by simp [D] : (0:ℝ) ∈ D), bidPayoff, hp t h, zeroU M hi hp (t+1)]
    ring
  · simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
termination_by m.T - t

private theorem utility_derivative_expansion {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ) :
    ∀ᵐ u ∂volume.restrict D, deriv (utility M t) u =
      ∑ j ∈ Finset.Ico t m.T, m.δ j * M.r j u * ∏ i ∈ Finset.Ico t j, (1 - M.r i u) := by
  by_cases ht : t < m.T
  · filter_upwards [(lemma_1 m M hi t ht).2.2, utility_derivative_expansion M hi (t+1)] with u h hu
    rw [h.2.2, hu, Finset.sum_eq_sum_Ico_succ_bot ht, Finset.mul_sum]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.prod_eq_prod_Ico_succ_bot (show t < j from (Finset.mem_Ico.mp hj).1)]
    ring
  · have he : utility M t = fun _ => 0 := by
      funext v
      simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
    simp [he, Finset.Ico_eq_empty_of_le (by omega : m.T ≤ t)]
termination_by m.T - t

theorem solution (m : Market) (M : Mechanism m) (hIC : IsIC M) (hVP : IsVP M) :
    ∀ t < m.T, ∀ v ∈ Icc (0 : ℝ) 1,
      utility M t v = ∫ u in (0 : ℝ)..v,
        ∑ j ∈ Finset.Ico t m.T, m.δ j * M.r j u * ∏ i ∈ Finset.Ico t j, (1 - M.r i u) := by
  intro t ht v hv
  have hLip : LipschitzOnWith 1 (utility M t) (uIcc 0 v) := by
    rw [uIcc_of_le hv.1,lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : x ∈ D := ⟨hx.1,hx.2.trans hv.2⟩
    have hy' : y ∈ D := ⟨hy.1,hy.2.trans hv.2⟩
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with h|h
    · obtain ⟨h₁,h₂⟩ := regular M hIC t x hx' y hy' h
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨h₁,h₂⟩ := regular M hIC t y hy' x hx' h
      rwa [abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h)]
  have he := hLip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [zeroU M hIC hVP,sub_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr_ae
  have hd := (ae_restrict_iff' measurableSet_Icc).mp (utility_derivative_expansion M hIC t)
  filter_upwards [hd] with u hu h
  rw [uIoc_of_le hv.1] at h
  exact hu ⟨h.1.le,h.2.trans hv.2⟩
