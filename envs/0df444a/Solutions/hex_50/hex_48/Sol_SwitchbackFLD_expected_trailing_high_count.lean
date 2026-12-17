-- Prove2me | solution 1 for SwitchbackFLD.expected_trailing_high_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:57.321023+00:00
-- url     : https://prove2.me/submissions/6b083edf-edd1-49dd-a58a-1d8bc7d8f97b

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD

private theorem high_run {T : ℕ} (Q : Fin 2 → ℝ) (hs : ∑ i, Q i = 1) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
    (∑ j : Fin T → Fin 2, (∏ k, Q (j k)) * (if ∃ u ∈ Finset.Icc t T, extendPath j (u-1) ≠ 0 then 0 else 1)) =
      Q 0 ^ (T+1-t) := by
  classical
  obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp ht
  let b : Fin T := ⟨t-1,by omega⟩
  let f (k : Fin T) (i : Fin 2) := if b ≤ k then (if i=0 then Q i else 0) else Q i
  have eq (j : Fin T → Fin 2) :
      (∏ k, Q (j k)) * (if ∃ u ∈ Finset.Icc t T, extendPath j (u-1) ≠ 0 then 0 else 1) = ∏ k, f k (j k) := by
    split_ifs with hex
    · obtain ⟨u,hu,hj⟩ := hex
      have hu' := Finset.mem_Icc.mp hu
      let k : Fin T := ⟨u-1,by omega⟩
      have hk : b ≤ k := by change t-1 ≤ u-1; omega
      have hv : j k ≠ 0 := by simpa only [extendPath, dif_pos k.isLt,k] using hj
      rw [mul_zero]; symm; exact Finset.prod_eq_zero (Finset.mem_univ k) (show f k (j k)=0 by simp [f,hk,hv])
    · rw [mul_one]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : b ≤ k
      · have hv : j k = 0 := by
          by_contra hv
          apply hex
          exact ⟨k+1,Finset.mem_Icc.mpr ⟨by change t-1 ≤ k.val at hk; omega, by omega⟩,by simpa [extendPath,k.isLt] using hv⟩
        simp [f,hk,hv]
      · simp [f,hk]
  rw [Finset.sum_congr rfl (fun j _ => eq j)]
  have fact := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin 2))) f
  simp only [Fintype.piFinset_univ] at fact
  rw [← fact]
  have row (k : Fin T) : ∑ i, f k i = (if b ≤ k then Q 0 else 1) := by
    by_cases hk : b ≤ k <;> simp [f,hk,hs]
  simp_rw [row]
  rw [← Finset.prod_filter]
  have eqs : Finset.univ.filter (b ≤ ·) = Finset.Ici b := by ext; simp
  rw [eqs,Finset.prod_const, Fin.card_Ici]
  congr 1
  dsimp [b]; omega

theorem solution (Q : Fin 2 → ℝ) (hq : ∀ i, 0 < Q i) (hs : ∑ i, Q i = 1) (T : ℕ) :
    (∑ j : Fin T → Fin 2, (∏ k, Q (j k)) *
      ∑ t ∈ Finset.Icc 1 T, (if ∃ u ∈ Finset.Icc t T, extendPath j (u-1) ≠ 0 then 0 else 1)) ≤ 1 / (1-Q 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun t ht => high_run Q hs t ht)]
  have hq1 : Q 0 < 1 := by rw [Fin.sum_univ_two] at hs; linarith [hq 1]
  let s := Finset.Icc 1 T
  let g (t : ℕ) := T+1-t
  have eq : (∑ t ∈ s, Q 0 ^ g t) = ∑ u ∈ s.image g, Q 0^u := by
    rw [Finset.sum_image]
    intro t ht u hu h; dsimp [g] at h; have := Finset.mem_Icc.mp ht; have := Finset.mem_Icc.mp hu; omega
  rw [show (∑ t ∈ Finset.Icc 1 T, Q 0 ^ (T+1-t)) = _ from eq]
  have gs := hasSum_geometric_of_lt_one (hq 0).le hq1
  rw [one_div, ← gs.tsum_eq]
  exact gs.summable.sum_le_tsum (s.image g) (fun k _ => pow_nonneg (hq 0).le k)
