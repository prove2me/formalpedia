-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_three_sides_close_pair
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:37:46.265749+00:00
-- url     : https://prove2.me/submissions/e1cf3c08-49de-4ec1-a922-e89dfcdd100f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Theorems.hex_72.hex_cc.Thm_CirclePackingConstants_thirty_six_box_grid_localization_certificate

set_option autoImplicit false

open CirclePackingConstants

private theorem adjacent_gap {d g v : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 60) (hg : 1 / 5 - 2 * d ≤ g)
    (hv : |v| ≤ 2 * d) (hsep : 1 / 25 < g ^ 2 + v ^ 2) :
    1 / 5 - d / 5 < g := by
  by_contra! h
  have hmin : (1 : ℝ) / 6 ≤ g := by linarith
  have hv2 : v ^ 2 ≤ (2 * d) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hv).1])
    (by linarith [(abs_le.mp hv).2])
  have hv3 : (2 * d) ^ 2 ≤ d / 15 := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hd')]
  have hprod : (d / 5) * (1 / 5 + g) ≤ (1 / 5 - g) * (1 / 5 + g) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hprod' : (d / 5) * (1 / 5 + 1 / 6) ≤ (d / 5) * (1 / 5 + g) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

private theorem line_deviation {d : ℝ} (x : Fin 6 → ℝ)
    (hleft : 0 ≤ x 0) (hright : x 5 ≤ 1)
    (hgap : ∀ i : Fin 5, 1 / 5 - d / 5 < x i.succ - x i.castSucc) :
    ∀ i : Fin 6, |x i - (i.val : ℝ) / 5| < d := by
  have h0 : 1 / 5 - d / 5 < x 1 - x 0 := hgap 0
  have h1 : 1 / 5 - d / 5 < x 2 - x 1 := hgap 1
  have h2 : 1 / 5 - d / 5 < x 3 - x 2 := hgap 2
  have h3 : 1 / 5 - d / 5 < x 4 - x 3 := hgap 3
  have h4 : 1 / 5 - d / 5 < x 5 - x 4 := hgap 4
  have hd : 0 < d := by linarith only [hleft, hright, h0, h1, h2, h3, h4]
  intro i
  fin_cases i
  all_goals
    first
    | change |x 0 - ((0 : ℕ) : ℝ) / 5| < d
    | change |x 1 - ((1 : ℕ) : ℝ) / 5| < d
    | change |x 2 - ((2 : ℕ) : ℝ) / 5| < d
    | change |x 3 - ((3 : ℕ) : ℝ) / 5| < d
    | change |x 4 - ((4 : ℕ) : ℝ) / 5| < d
    | change |x 5 - ((5 : ℕ) : ℝ) / 5| < d
    rw [abs_lt]
    norm_num
    constructor <;> linarith

private theorem close_pair_near_grid (p : Fin 36 → Point)
    (hbox : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1)
    (f : Fin 6 × Fin 6 ↪ Fin 36)
    (hnear : ∀ a b : Fin 6,
      |(p (f (a, b))).1 - (a.val : ℝ) / 5| ≤ 1 / 60 ∧
      |(p (f (a, b))).2 - (b.val : ℝ) / 5| ≤ 1 / 60) :
    ∃ i j, i ≠ j ∧ sqDist (p i) (p j) ≤ (1 : ℝ) / 25 := by
  by_contra! hsep
  let dev (ab : Fin 6 × Fin 6) : ℝ :=
    max (|(p (f ab)).1 - (ab.1.val : ℝ) / 5|)
      (|(p (f ab)).2 - (ab.2.val : ℝ) / 5|)
  obtain ⟨ab, -, hab⟩ := Finset.exists_max_image Finset.univ dev
    ⟨(0, 0), Finset.mem_univ _⟩
  let d := dev ab
  have hdev (a b : Fin 6) :
      |(p (f (a, b))).1 - (a.val : ℝ) / 5| ≤ d ∧
      |(p (f (a, b))).2 - (b.val : ℝ) / 5| ≤ d := by
    have h := hab (a, b) (Finset.mem_univ _)
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hd : 0 ≤ d := (abs_nonneg _).trans (hdev ab.1 ab.2).1
  have hd' : d ≤ 1 / 60 := max_le (hnear ab.1 ab.2).1 (hnear ab.1 ab.2).2
  have hstep (i : Fin 5) :
      (i.succ.val : ℝ) / 5 = (i.castSucc.val : ℝ) / 5 + 1 / 5 := by
    simp [Fin.val_succ]
    ring
  have hx (a b : Fin 6) : |(p (f (a, b))).1 - (a.val : ℝ) / 5| < d := by
    apply line_deviation (fun i => (p (f (i, b))).1)
      (hbox _).1 (hbox _).2.1
    intro i
    have hu := abs_le.mp (hdev i.succ b).1
    have hl := abs_le.mp (hdev i.castSucc b).1
    have hv := abs_le.mp (hdev i.succ b).2
    have hw := abs_le.mp (hdev i.castSucc b).2
    have hne : f (i.succ, b) ≠ f (i.castSucc, b) := by
      intro h
      have hi := congrArg (fun ab : Fin 6 × Fin 6 => ab.1.val) (f.injective h)
      simp [Fin.val_succ] at hi
    exact adjacent_gap hd hd' (by linarith [hstep i])
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (hsep _ _ hne)
  have hy (a b : Fin 6) : |(p (f (a, b))).2 - (b.val : ℝ) / 5| < d := by
    apply line_deviation (fun i => (p (f (a, i))).2)
      (hbox _).2.2.1 (hbox _).2.2.2
    intro i
    have hu := abs_le.mp (hdev a i.succ).2
    have hl := abs_le.mp (hdev a i.castSucc).2
    have hv := abs_le.mp (hdev a i.succ).1
    have hw := abs_le.mp (hdev a i.castSucc).1
    have hne : f (a, i.succ) ≠ f (a, i.castSucc) := by
      intro h
      have hi := congrArg (fun ab : Fin 6 × Fin 6 => ab.2.val) (f.injective h)
      simp [Fin.val_succ] at hi
    have hs := hsep _ _ hne
    unfold sqDist at hs
    exact adjacent_gap (v := (p (f (a, i.succ))).1 - (p (f (a, i.castSucc))).1)
      hd hd' (by linarith [hstep i])
      (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rwa [add_comm] at hs)
  have hlt : d < d := max_lt (hx ab.1 ab.2) (hy ab.1 ab.2)
  exact (lt_irrefl d) hlt

private theorem bucket_gap {x y : ℝ} {a b : ℕ}
    (ha : (a : ℝ) ≤ x ∧ x < (a : ℝ) + 1)
    (hb : (b : ℝ) ≤ y ∧ y < (b : ℝ) + 1) :
    (x - y) ^ 2 ≤ (|(a : ℝ) - b| + 1) ^ 2 := by
  have hl := neg_le_abs ((a : ℝ) - b)
  have hu := le_abs_self ((a : ℝ) - b)
  apply sq_le_sq' <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem near_of_bucket {m k : ℕ} {x : ℝ} {a : Fin 6}
    (hm : 0 < (m : ℝ))
    (hk : (k : ℝ) ≤ 60 * (m : ℝ) * x ∧ 60 * (m : ℝ) * x < (k : ℝ) + 1)
    (h : |(k : ℤ) - 12 * (m : ℤ) * a.val| < (m : ℤ)) :
    |x - (a.val : ℝ) / 5| ≤ 1 / 60 := by
  have hb : |(k : ℤ) - 12 * (m : ℤ) * a.val| + 1 ≤ (m : ℤ) := by omega
  have hr : |(k : ℝ) - 12 * (m : ℝ) * a.val| + 1 ≤ (m : ℝ) := by exact_mod_cast hb
  have hdist := abs_le.mp (show |(k : ℝ) - 12 * (m : ℝ) * a.val| ≤ (m : ℝ) - 1 by
    linarith)
  have hscale : 0 < 60 * (m : ℝ) := by positivity
  rw [abs_le]
  constructor
  · by_contra! hbad
    have hbad' := mul_pos hscale (sub_pos.mpr hbad)
    nlinarith only [hdist.1, hdist.2, hk.1, hk.2, hbad']
  · by_contra! hbad
    have hbad' := mul_pos hscale (sub_pos.mpr hbad)
    nlinarith only [hdist.1, hdist.2, hk.1, hk.2, hbad']

theorem solution :
    ∀ p : Fin 36 → Point,
      (∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) →
      (∃ i, (p i).1 = 0) →
      (∃ j, (p j).2 = 0) →
      ((∃ i, (p i).1 = 1) ∨ (∃ j, (p j).2 = 1)) →
      ∃ i j, i ≠ j ∧ sqDist (p i) (p j) ≤ (1 : ℝ) / 25 := by
  intro p hbox hleft hbottom hopposite
  by_contra! hsep
  obtain ⟨m, hm, hcert⟩ := thirty_six_box_grid_localization_certificate
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hscale : 0 < 60 * (m : ℝ) := by positivity
  let bucket (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Fin (60 * m + 1) :=
    ⟨⌊60 * (m : ℝ) * x⌋₊, Nat.lt_succ_of_le (by
      apply Nat.le_of_lt_succ
      apply (Nat.floor_lt (mul_nonneg hscale.le hx)).2
      push_cast
      linarith [mul_le_mul_of_nonneg_left hx' hscale.le])⟩
  let q (i : Fin 36) : Fin (60 * m + 1) × Fin (60 * m + 1) :=
    (bucket (p i).1 (hbox i).1 (hbox i).2.1, bucket (p i).2 (hbox i).2.2.1 (hbox i).2.2.2)
  have hb (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      ((bucket x hx hx').val : ℝ) ≤ 60 * (m : ℝ) * x ∧
      60 * (m : ℝ) * x < ((bucket x hx hx').val : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hscale.le hx), Nat.lt_floor_add_one _⟩
  have hzero (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (h : x = 0) :
      (bucket x hx hx').val = 0 := by
    simp [bucket, h]
  have hone (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (h : x = 1) :
      (bucket x hx hx').val = 60 * m := by
    have heq : 60 * (m : ℝ) * x = ((60 * m : ℕ) : ℝ) := by simp [h]
    change ⌊60 * (m : ℝ) * x⌋₊ = 60 * m
    rw [heq, Nat.floor_natCast]
  have hql : ∃ i, (q i).1.val = 0 := by
    obtain ⟨i, hi⟩ := hleft
    exact ⟨i, hzero _ (hbox i).1 (hbox i).2.1 hi⟩
  have hqb : ∃ i, (q i).2.val = 0 := by
    obtain ⟨i, hi⟩ := hbottom
    exact ⟨i, hzero _ (hbox i).2.2.1 (hbox i).2.2.2 hi⟩
  have hqo : (∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m) := by
    rcases hopposite with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, hone _ (hbox i).1 (hbox i).2.1 hi⟩
    · exact Or.inr ⟨i, hone _ (hbox i).2.2.1 (hbox i).2.2.2 hi⟩
  have hbx (i : Fin 36) :
      ((q i).1.val : ℝ) ≤ 60 * (m : ℝ) * (p i).1 ∧
      60 * (m : ℝ) * (p i).1 < ((q i).1.val : ℝ) + 1 :=
    hb _ (hbox i).1 (hbox i).2.1
  have hby (i : Fin 36) :
      ((q i).2.val : ℝ) ≤ 60 * (m : ℝ) * (p i).2 ∧
      60 * (m : ℝ) * (p i).2 < ((q i).2.val : ℝ) + 1 :=
    hb _ (hbox i).2.2.1 (hbox i).2.2.2
  obtain ⟨f, hf⟩ := hcert q hql hqb hqo (by
    intro i j hij
    have hrs :
        (12 * (m : ℝ)) ^ 2 <
          (60 * (m : ℝ) * (p i).1 - 60 * (m : ℝ) * (p j).1) ^ 2 +
          (60 * (m : ℝ) * (p i).2 - 60 * (m : ℝ) * (p j).2) ^ 2 := by
      calc
        (12 * (m : ℝ)) ^ 2 = (60 * (m : ℝ)) ^ 2 * (1 / 25) := by ring
        _ < (60 * (m : ℝ)) ^ 2 * sqDist (p i) (p j) :=
          mul_lt_mul_of_pos_left (hsep i j hij) (by positivity)
        _ = _ := by unfold sqDist; ring
    have hs :
        (12 * (m : ℝ)) ^ 2 <
          (|((q i).1.val : ℝ) - (q j).1.val| + 1) ^ 2 +
          (|((q i).2.val : ℝ) - (q j).2.val| + 1) ^ 2 :=
      hrs.trans_le (add_le_add (bucket_gap (hbx i) (hbx j)) (bucket_gap (hby i) (hby j)))
    exact_mod_cast hs)
  obtain ⟨i, j, hij, hij'⟩ := close_pair_near_grid p hbox f (by
    intro a b
    exact ⟨near_of_bucket hmr (hbx (f (a, b))) (hf a b).1,
      near_of_bucket hmr (hby (f (a, b))) (hf a b).2⟩)
  exact (not_lt_of_ge hij') (hsep i j hij)
