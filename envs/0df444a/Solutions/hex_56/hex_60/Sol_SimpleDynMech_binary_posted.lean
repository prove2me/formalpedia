-- Prove2me | solution 1 for SimpleDynMech.binary_posted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:18:09.443334+00:00
-- url     : https://prove2.me/submissions/ae04a4bb-32c1-4fe2-b157-323ec4304248

import Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes
import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue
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

private theorem zeroU {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) (t : ℕ) :
    utility M t 0 = 0 := by
  by_cases h : t < m.T
  · rw [truth M hi h (by simp [D] : (0:ℝ) ∈ D), bidPayoff, hp t h, zeroU M hi hp (t+1)]
    ring
  · simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
termination_by m.T - t

private noncomputable def qty {m : Market} (M : Mechanism m) (d : ℕ → ℝ) (t : ℕ) (v : ℝ) : ℝ :=
  if h : t < m.T then d t * M.r t v + (1-M.r t v) * qty M d (t+1) v else 0
termination_by m.T-t

private noncomputable abbrev Q {m : Market} (M : Mechanism m) := qty M m.δ
private noncomputable abbrev S {m : Market} (M : Mechanism m) := qty M (fun _ => 1)

private theorem qb {m : Market} (M : Mechanism m) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    S M t v ∈ D ∧ 0 ≤ Q M t v ∧ ∀ k, k ≤ t → k < m.T →
      Q M t v ≤ m.δ k * S M t v := by
  by_cases ht : t < m.T
  · obtain ⟨hs,hq,hδ⟩ := qb M (t+1) hv
    have hr := M.r_mem t ht v hv
    have h := sub_nonneg.mpr hr.2
    simp only [Q,S,qty.eq_def M _ t v,dif_pos ht,one_mul]
    refine ⟨⟨add_nonneg hr.1 (mul_nonneg h hs.1),?_⟩,add_nonneg (mul_nonneg (m.δ_pos t ht).le hr.1) (mul_nonneg h hq),?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hs.2 h]
    · intro k hkt hk
      nlinarith only [mul_le_mul_of_nonneg_right (m.δ_antitone k t hkt ht) hr.1,
        mul_le_mul_of_nonneg_left (hδ k (by omega) hk) h]
  · simp [S,Q,qty.eq_def M _ t v,ht,D]
termination_by m.T-t

private theorem qslope {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ)
    {v : ℝ} (hv : v ∈ D) : Q M t v ∈ subdiffIcc (utility M t) v := by
  by_cases ht : t < m.T
  · rw [Q,qty.eq_def,dif_pos ht]
    exact (lemma_1 m M hi t ht).2.1 v hv _ (qslope M hi (t+1) hv)
  · intro w hw
    simp [Q,qty.eq_def M _ t v,ht,utility,Nat.sub_eq_zero_of_le (by omega : m.T ≤ t),utilityAux]
termination_by m.T-t


theorem solution (m : Market) (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    (hr : ∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, M.r t v = 0 ∨ M.r t v = 1) :
    IsPostedPriceMech M := by
  intro t ht
  have h0 : (0:ℝ) ∈ D := by simp [D]
  have bound v (hv : v ∈ D) : utility M (t+1) v ≤ m.δ t * v := by
    have h := qslope M hi (t+1) hv 0 h0
    rw [zeroU M hi hp] at h
    obtain ⟨hs,_,hb⟩ := qb M (t+1) hv
    have hh := (hb t (by omega) ht).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (m.δ_pos t ht).le] : _ ≤ m.δ t)
    nlinarith only [h,mul_le_mul_of_nonneg_right hh hv.1]
  have wait v (hv : v ∈ D) : menuPayoff M t v 0 0 ≤ menuPayoff M t v (M.r t v) (M.p t v) := by
    have h := hi t ht v hv 0 h0
    unfold menuPayoff bidPayoff at *
    rw [hp t ht] at h
    nlinarith only [h,mul_nonneg (M.r_mem t ht 0 h0).1 (sub_nonneg.mpr (bound v hv))]
  have zp v (hv : v ∈ D) (h : M.r t v = 0) : M.p t v = 0 := by
    have hh := wait v hv
    simp [menuPayoff,h] at hh
    linarith [(M.p_mem t ht v hv).1]
  by_cases hex : ∃ b ∈ D, M.r t b = 1
  · obtain ⟨b,hb,he⟩ := hex
    refine ⟨M.p t b, fun v hv => ⟨?_,wait v hv,?_⟩⟩
    · rcases hr t ht v hv with h|h
      · exact Or.inl ⟨h,zp v hv h⟩
      · have h₁ := hi t ht v hv b hb
        have h₂ := hi t ht b hb v hv
        simp [bidPayoff,h,he] at h₁ h₂
        exact Or.inr ⟨h,by linarith⟩
    · simpa only [menuPayoff,bidPayoff,he] using hi t ht v hv b hb
  · refine ⟨1, fun v hv => ⟨?_,wait v hv,?_⟩⟩
    · have h := (hr t ht v hv).resolve_right (fun h => hex ⟨v,hv,h⟩)
      exact Or.inl ⟨h,zp v hv h⟩
    · apply le_trans _ (wait v hv)
      have h := qslope M hi (t+1) h0 v hv
      rw [zeroU M hi hp] at h
      simp [menuPayoff]
      nlinarith only [h,mul_nonneg (qb M (t+1) h0).2.1 hv.1,
        mul_le_mul_of_nonneg_right (m.δ_le_one t ht) hv.1,hv.2]
