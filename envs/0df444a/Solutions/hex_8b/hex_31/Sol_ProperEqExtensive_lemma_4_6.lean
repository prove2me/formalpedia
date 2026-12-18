-- Prove2me | solution 1 for ProperEqExtensive.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:52:51.679606+00:00
-- url     : https://prove2.me/submissions/7ad3f7e6-f382-4083-8415-506f244e4d92

import Theorems.hex_dc.hex_5c.Thm_ProperEqExtensive_lemma_4_3
import Theorems.hex_70.hex_eb.Thm_ProperEqExtensive_lemma_4_5

open ProperEqExtensive Classical

private lemma support_through (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {i : Fin T.m} (hi : i ∈ T.suppSeq s) : s ∈ T.pureThrough i := by
  refine Finset.mem_filter.mpr ⟨hs, ?_⟩
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
  have h := (Finset.mem_filter.mp hi).2
  simpa [TFDP.toReal] using h

private lemma played_value_le (T : TFDP) (u : Fin T.m → ℝ) {s : Fin T.m → ℝ}
    {i : Fin T.m} (hs : s ∈ T.pureThrough i) : ip u s ≤ T.ustar u i := by
  obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hs
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
  refine le_csSup ?_ ⟨T.toReal b, ⟨(Finset.mem_filter.mp hb).2, hi⟩, rfl⟩
  refine ⟨∑ k, |u k|, ?_⟩
  rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
  have hub (k) : x k ≤ 1 := by
    induction k using (measure T.depth).wf.induction
    rename_i k ih
    cases hd : T.dec k with
    | none => rw [(T.dec_eq_none_iff k).mp hd, hx.1]
    | some j =>
      refine le_trans ?_ (ih (T.parent j) (T.depth_lt k j hd))
      rw [hx.2.1 j]
      exact Finset.single_le_sum (f := x) (fun a _ => hx.2.2 a)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  exact Finset.sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_right (le_abs_self (u k)) (hx.2.2 k)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hub k))

private lemma large_bounds (T : TFDP) (xs : Fin T.m → ℝ) (sel : Fin T.m → (Fin T.m → ℝ))
    (c : (Fin T.m → ℝ) → (Fin T.m → ℝ) → ℝ) (hc : ∀ t ∈ T.pure, T.IsAffineRep sel t (c t))
    (α : (Fin T.m → ℝ) → ℝ) (hα : ∀ t, |α t| ≤ T.lamBar xs sel t)
    (hn : 0 < (T.nPure : ℝ)) (hm : 0 < (T.m : ℝ))
    (s : Fin T.m → ℝ) (hs : s ∈ T.sStar xs sel) :
    T.behav xs s / 2 ≤ T.lamStar xs sel c α s ∧ T.lamStar xs sel c α s ≤ 2 * T.behav xs s := by
  have hpos := (abs_nonneg _).trans ((hα s).trans (Finset.mem_filter.mp hs).2.le)
  have hdiff : |T.lamStar xs sel c α s - T.behav xs s| ≤ T.behav xs s / 2 := by
    unfold TFDP.lamStar
    rw [add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b :=
      ∑ _t ∈ T.pure \ T.sStar xs sel, T.behav xs s / (2 * T.nPure)) ?_ ?_)
    · apply Finset.sum_le_sum
      intro t ht
      obtain ⟨htp, htn⟩ := Finset.mem_sdiff.mp ht
      have hne : s ≠ t := fun e => htn (e ▸ hs)
      rw [if_neg hne, zero_sub, abs_mul, abs_neg]
      by_cases hb : s ∈ T.basisB sel t
      · rw [Finset.sum_eq_single_of_mem s hb (fun b _ h => by simp [Ne.symm h]), if_pos rfl,
          mul_one]
        refine (mul_le_mul (hα t) ((hc t htp).2.2 s hb) (abs_nonneg _) ((abs_nonneg _).trans (hα t))).trans ?_
        have hmin := csInf_le ((T.basisB sel t).finite_toSet.image (T.behav xs)).bddBelow
          (show T.behav xs s ∈ T.behav xs '' (T.basisB sel t : Set _) from ⟨s, hb, rfl⟩)
        unfold TFDP.lamBar
        field_simp
        exact hmin
      · rw [Finset.sum_eq_zero (fun b h => by
          have hne' : s ≠ b := fun e => hb (e.symm ▸ h)
          simp [hne']), abs_zero, mul_zero]
        positivity
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((T.pure \ T.sStar xs sel).card : ℝ) ≤ T.nPure := by
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset :
          (T.pure \ T.sStar xs sel).card ≤ T.pure.card)
      refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ T.behav xs s / (2 * T.nPure))).trans ?_
      field_simp
      exact le_rfl
  constructor <;> linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2, hpos]

theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel) (hε1 : ε ≤ 1)
    (c : (Fin T.m → ℝ) → (Fin T.m → ℝ) → ℝ) (hc : ∀ s ∈ T.pure, T.IsAffineRep sel s (c s))
    (α : (Fin T.m → ℝ) → ℝ) (hα : ∀ s, |α s| ≤ T.lamBar xs sel s) :
    ∀ s ∈ T.sStar xs sel, ∀ s' ∈ T.sStar xs sel, ip u s < ip u s' →
      T.lamStar xs sel c α s ≤ ε * T.lamStar xs sel c α s' := by
  intro s hs s' hs' hlt
  obtain ⟨hp, hlarge⟩ := Finset.mem_filter.mp hs
  obtain ⟨hp', hlarge'⟩ := Finset.mem_filter.mp hs'
  have hn : 0 < (T.nPure : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨s, hp⟩ : 0 < T.pure.card)
  have hm1 : (1 : ℝ) ≤ T.m := by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos T.root))
  have hm : 0 < (T.m : ℝ) := zero_lt_one.trans_le hm1
  have he := hctx.1
  have hscale : T.epsHat ε ≤ ε / (8 * (T.nPure : ℝ) ^ 2 * T.m) := by
    unfold TFDP.epsHat
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_succ]
    exact mul_le_of_le_one_left he.le (pow_le_one₀ he.le hε1)
  have hsmall : T.epsHat ε ≤ 1 / (2 * (T.nPure : ℝ) ^ 2 * T.m) := by
    refine hscale.trans ?_
    field_simp
    linarith only [hε1]
  have hstrict : T.epsHat ε < 1 / (T.nPure : ℝ) ^ 2 := by
    refine hsmall.trans_lt ?_
    field_simp
    linarith only [hm1]
  have hsel (i) := (lemma_4_3 T u ε xs sel hctx i).2.2.1 hstrict
  have hex : ∃ b ∈ T.basisB sel s, ip u b ≤ ip u s := by
    by_contra! h
    exact hlarge.not_ge (lemma_4_5 T u ε xs sel hctx hsmall s hp h)
  obtain ⟨b, hb, hbu⟩ := hex
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  have hsi := support_through T hp hi
  have hiu : T.ustar u i = ip u s := by
    rw [hsel i] at hbu
    exact le_antisymm hbu (played_value_le T u hsi)
  have hprob : T.behav xs s ≤ xs i := by
    refine le_trans ?_ (lemma_4_3 T u ε xs sel hctx i).1.1
    by_cases heq : s = sel i
    · rw [heq]
    exact ((hctx.2.2 i).2 s hsi heq).le
  -- Every basis element of s' has utility above that of s, including the least probable one.
  have hne : (T.basisB sel s').Nonempty := by
    have hr : s' T.root = 1 := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp'
      exact (Finset.mem_filter.mp hv).2.1
    exact ⟨sel T.root, Finset.mem_image.mpr ⟨T.root, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [hr]⟩, rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (T.behav xs) hne
  have hleast : IsLeast (T.behav xs '' (T.basisB sel s' : Set _)) (T.behav xs a) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hmin v hv
  unfold TFDP.lamBar at hlarge'
  rw [hleast.csInf_eq] at hlarge'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  have hu : T.ustar u i < T.ustar u j := by
    rw [hiu]
    exact hlt.trans_le (played_value_le T u (support_through T hp' hj))
  have hseq := hctx.2.1.2.2 i j hu
  have hjp := hctx.2.1.2.1 j
  have hlow : xs j / (4 * (T.nPure : ℝ) ^ 2 * T.m) ≤ T.lamStar xs sel c α s' := by
    refine le_trans ?_ (large_bounds T xs sel c hc α hα hn hm s' hs').1
    calc
      _ = xs j / T.nPure / (2 * T.nPure * T.m) / 2 := by field_simp; norm_num
      _ ≤ T.behav xs (sel j) / (2 * T.nPure * T.m) / 2 := by
        gcongr
        exact (lemma_4_3 T u ε xs sel hctx j).1.2
      _ ≤ _ := by gcongr
  calc
    _ ≤ 2 * T.behav xs s := (large_bounds T xs sel c hc α hα hn hm s hs).2
    _ ≤ 2 * (T.epsHat ε * xs j) := by gcongr; exact hprob.trans hseq
    _ ≤ 2 * (ε / (8 * (T.nPure : ℝ) ^ 2 * T.m) * xs j) := by gcongr
    _ = ε * (xs j / (4 * (T.nPure : ℝ) ^ 2 * T.m)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow he.le
