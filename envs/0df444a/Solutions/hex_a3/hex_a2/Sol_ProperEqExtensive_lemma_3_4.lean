-- Prove2me | solution 1 for ProperEqExtensive.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:27:33.26519+00:00
-- url     : https://prove2.me/submissions/11103ab9-37cf-42ed-aad8-1524496adaee

import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

open ProperEqExtensive

private lemma vertex_cases {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) :
    (s 0 = 1 ∧ wz w s = 0) ∨
    (s 0 = 0 ∧ (wz w s = 1 ∨ ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1)) := by
  obtain ⟨⟨h0, h1, hb, hc⟩, he⟩ := hs
  rcases h1.eq_or_lt with h | h
  · left
    refine ⟨h, Finset.sum_eq_zero fun i _ => ?_⟩
    have hi := hb i
    rw [h, sub_self, abs_nonpos_iff] at hi
    rw [hi, mul_zero]
  have ht : s 0 = 0 := by
    by_contra hne
    let a : Fin (d + 1) → ℝ := fun j => if j = 0 then 1 else 0
    let b : Fin (d + 1) → ℝ := fun j => if j = 0 then 0 else s j / (1 - s 0)
    have hp := sub_pos.mpr h
    have ha : a ∈ partX w := by simp [partX, a, wz]
    have hbase : b ∈ partX w := by
      simp only [partX, Set.mem_ofPred_eq, b, ite_true, sub_zero, Fin.succ_ne_zero, ite_false]
      refine ⟨le_rfl, zero_le_one, fun i => ?_, ?_⟩
      · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
        exact hb i
      · simpa [wz, mul_div_assoc, Finset.sum_div, Fin.succ_ne_zero] using
          (div_le_one hp).mpr hc
    have heq := he ha hbase ⟨s 0, 1 - s 0, lt_of_le_of_ne h0 (Ne.symm hne), hp,
      by ring, by
        ext j
        by_cases hj : j = 0
        · simp [a, b, hj]
        · simp [a, b, hj, mul_div_cancel₀ _ hp.ne']⟩
    exact h.ne (by simpa [a] using (congrFun heq 0).symm)
  right
  rw [ht, sub_zero] at hc
  refine ⟨ht, hc.eq_or_lt.imp_right fun hsl i => ?_⟩
  have hi := hb i
  rw [ht, sub_zero] at hi
  by_contra! hn
  have hl := (abs_le.mp hi).1.lt_of_ne (Ne.symm hn.2)
  have hu := (abs_le.mp hi).2.lt_of_ne hn.1
  let δ := min (min (1 - s i.succ) (s i.succ + 1)) ((1 - wz w s) / (|(w i : ℝ)| + 1))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (div_pos (by linarith) (by positivity))
  let shift (t : ℝ) (j : Fin (d + 1)) := s j + if j = i.succ then t else 0
  have mem (t : ℝ) (hdt : |t| ≤ δ) : shift t ∈ partX w := by
    obtain ⟨⟨hup, hlo⟩, hw⟩ := (and_congr_left' (le_min_iff)).mp (le_min_iff.mp hdt)
    have hz : shift t 0 = 0 := by simp [shift, ht, (Fin.succ_ne_zero i).symm]
    refine ⟨hz.ge, hz.le.trans zero_le_one, fun j => ?_, ?_⟩
    · rw [hz, sub_zero]
      by_cases hij : j = i
      · simp only [shift, hij, ite_true, abs_le]
        constructor <;> linarith [le_abs_self t, neg_le_abs t]
      · simpa [shift, hij, ht] using hb j
    · have heq : wz w (shift t) = wz w s + (w i : ℝ) * t := by
        simp [wz, shift, mul_add, Finset.sum_add_distrib, mul_ite]
      rw [heq, hz, sub_zero]
      have := (le_div_iff₀ (by positivity : 0 < |(w i : ℝ)| + 1)).mp hw
      have hab := le_abs_self ((w i : ℝ) * t)
      rw [abs_mul] at hab
      nlinarith [abs_nonneg t]
  have eq := he (mem δ (abs_of_pos hδ).le) (mem (-δ) (by rw [abs_neg, abs_of_pos hδ]))
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift]
      split <;> ring⟩
  have hbad : s i.succ + δ = s i.succ := by simpa [shift] using congrFun eq i.succ
  linarith

private lemma base_low {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1) (h : wz w s < -(1/2)) :
    wz w s ≤ -1 ∧ 1 ≤ wnorm1 w := by
  let z : Fin d → ℤ := fun i => if s i.succ = 1 then 1 else -1
  have hz (i : Fin d) : s i.succ = (z i : ℝ) := by
    rcases hs i with h' | h' <;> norm_num [z, h']
  have hw : wz w s = ((∑ i, w i * z i : ℤ) : ℝ) := by simp [wz, hz]
  have hneg : (∑ i, w i * z i : ℤ) < 0 := by
    have : ((∑ i, w i * z i : ℤ) : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hle : wz w s ≤ -1 := by
    rw [hw]
    exact_mod_cast (show (∑ i, w i * z i : ℤ) ≤ -1 by omega)
  refine ⟨hle, le_trans (by linarith : (1 : ℝ) ≤ -wz w s) ?_⟩
  unfold wz wnorm1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases hs i with hi | hi
  · simpa [hi] using neg_le_abs (w i : ℝ)
  · simpa [hi] using le_abs_self (w i : ℝ)

theorem solution {d : ℕ} (w : Fin d → ℤ) (s s' : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (hs' : s' ∈ Set.extremePoints ℝ (partX w))
    (h : partUtilde w s' < partUtilde w s) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (y = 1 → wnorm1 w ≠ 1) → partU w s' y < partU w s y := by
  intro y hy hy1 hend
  let c := y / (3 * (1 + wnorm1 w))
  have hw : 0 ≤ wnorm1 w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd : 0 < 3 * (1 + wnorm1 w) := by positivity
  have hc : 0 ≤ c := div_nonneg hy hd.le
  have hc1 : c < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  change partUtilde w s' + c * (1 - wz w s' - 2 * s' 0) <
    partUtilde w s + c * (1 - wz w s - 2 * s 0)
  unfold partUtilde at *
  rcases vertex_cases w s hs with ⟨ha, hb⟩ | ⟨ha, _⟩ <;>
    rcases vertex_cases w s' hs' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · linarith
  · rw [ha, hb, ha'] at h ⊢
    obtain ⟨hlo, hnorm⟩ := base_low w s' (hb'.resolve_left (by linarith)) (by linarith)
    have hc6 : c < 1 / 6 := by
      apply (div_lt_iff₀ hd).mpr
      rcases hy1.lt_or_eq with hlt | heq
      · linarith
      · linarith [lt_of_le_of_ne hnorm (Ne.symm (hend heq))]
    nlinarith only [hc6, mul_nonneg (sub_nonneg.mpr hc1.le) (sub_nonneg.mpr hlo)]
  · rw [ha, ha', hb'] at h ⊢
    nlinarith only [h, hc, mul_pos (sub_pos.mpr hc1) (show 0 < wz w s + 1/2 by linarith)]
  · rw [ha, ha'] at h ⊢
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < wz w s - wz w s' by linarith)]
