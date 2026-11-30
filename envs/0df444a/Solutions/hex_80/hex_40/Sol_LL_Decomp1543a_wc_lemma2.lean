-- Prove2me | solution 1 for LL_Decomp1543a.wc_lemma2
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T07:07:49.474071+00:00
-- url     : https://prove2.me/submissions/c16a16cc-3806-4ec7-8b08-abb20e30bf45

import Mathlib
import Definitions.hex_a1.hex_6d.Def_LL_Decomp1543a_nint
import Definitions.hex_8e.hex_c1.Def_LL_Decomp1543a_minK
import Definitions.hex_64.hex_4e.Def_LL_Decomp1543a_Dioph
import Definitions.hex_e9.hex_03.Def_LL_Decomp1543a_WCLemma2

open Real Finset ArithmeticFunction

namespace Sol_LL_Decomp1543a_wc

open LL_Decomp1543a

noncomputable section

lemma nint_nonneg (θ : ℝ) : 0 ≤ nint θ := by unfold nint; positivity

lemma minK_nonneg {X : ℝ} (hX : 0 < X) (θ : ℝ) : 0 ≤ minK X θ := by
  unfold minK
  split_ifs
  · exact hX.le
  · exact le_min hX.le (by have := nint_nonneg θ; positivity)

lemma minK_le_X (X θ : ℝ) : minK X θ ≤ X := by
  unfold minK
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma minK_le_inv {X θ c : ℝ} (hc : 0 < c) (h : c ≤ nint θ) : minK X θ ≤ 1 / (2 * c) := by
  unfold minK
  have hne : nint θ ≠ 0 := by intro h0; rw [h0] at h; linarith
  rw [if_neg hne]
  exact le_trans (min_le_right _ _) (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma nint_int_add (s : ℤ) (y : ℝ) : nint ((s : ℝ) + y) = nint y := by
  unfold nint
  rw [show (s : ℝ) + y = y + s by ring, round_add_intCast]
  push_cast
  ring_nf

lemma nint_lower {y : ℝ} (h1 : -1 / 2 ≤ y) (h2 : y ≤ 3 / 2) : min |y| |y - 1| ≤ nint y := by
  unfold nint
  set k := round y
  rcases le_or_gt k (-1) with hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    calc min |y| |y - 1| ≤ |y| := min_le_left _ _
      _ ≤ y + 1 := by rw [abs_le]; constructor <;> linarith
      _ ≤ |y - k| := le_trans (by linarith) (le_abs_self _)
  rcases le_or_gt k 0 with hk0 | hk0
  · have : k = 0 := by omega
    rw [this]; simp
  rcases le_or_gt k 1 with hk1 | hk1
  · have : k = 1 := by omega
    rw [this]; simp
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    calc min |y| |y - 1| ≤ |y - 1| := min_le_right _ _
      _ ≤ 2 - y := by rw [abs_le]; constructor <;> linarith
      _ ≤ |y - k| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

/-- The majorant on residues. -/
def G (q : ℕ) (X : ℝ) (r : ℕ) : ℝ :=
  if 2 ≤ r ∧ r + 3 ≤ q then (q : ℝ) / (2 * min ((r : ℝ) - 1) ((q : ℝ) - r - 2)) else X

lemma G_nonneg {q : ℕ} {X : ℝ} (hX : 0 < X) (r : ℕ) : 0 ≤ G q X r := by
  unfold G
  split_ifs with h
  · have h1 : (2 : ℝ) ≤ r := by exact_mod_cast h.1
    have h2 : (r : ℝ) + 3 ≤ q := by exact_mod_cast h.2
    have : 0 < min ((r : ℝ) - 1) ((q : ℝ) - r - 2) := lt_min (by linarith) (by linarith)
    positivity
  · exact hX.le

lemma harm_lt (K : ℕ) : ∑ k ∈ Icc 1 K, (1 : ℝ) / k < eulerMascheroniConstant + Real.log (K + 1) := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant K
  unfold Real.eulerMascheroniSeq at h
  have hH : (harmonic K : ℝ) = ∑ k ∈ Icc 1 K, (1 : ℝ) / k := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hH] at h
  linarith

lemma reindex_low (M : ℕ) :
    ∑ r ∈ Icc 2 M, (1 : ℝ) / ((r : ℝ) - 1) = ∑ k ∈ Icc 1 (M - 1), (1 : ℝ) / k := by
  apply Finset.sum_nbij' (fun r => r - 1) (fun k => k + 1)
  · intro r hr; simp only [mem_Icc] at hr ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro r hr; simp only [mem_Icc] at hr; omega
  · intro k hk; simp only [mem_Icc] at hk; omega
  · intro r hr
    simp only [mem_Icc] at hr
    rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma reindex_high (q M : ℕ) :
    ∑ r ∈ Icc (M + 1) (q - 3), (1 : ℝ) / ((q : ℝ) - r - 2) = ∑ k ∈ Icc 1 (q - 3 - M), (1 : ℝ) / k := by
  apply Finset.sum_nbij' (fun r => q - 2 - r) (fun k => q - 2 - k)
  · intro r hr; simp only [mem_Icc] at hr ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk ⊢; omega
  · intro r hr; simp only [mem_Icc] at hr; omega
  · intro k hk; simp only [mem_Icc] at hk; omega
  · intro r hr
    simp only [mem_Icc] at hr
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma good_sum (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Icc 2 (q - 3), (q : ℝ) / (2 * min ((r : ℝ) - 1) ((q : ℝ) - r - 2)) ≤ q * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  rcases lt_or_ge q 5 with hq5 | hq5
  · rw [Finset.Icc_eq_empty (by omega), sum_empty]; positivity
  set M := (q - 1) / 2 with hM
  have hsplit : ∑ r ∈ Icc 2 (q - 3), (q : ℝ) / (2 * min ((r : ℝ) - 1) ((q : ℝ) - r - 2)) ≤
      (q : ℝ) / 2 * (∑ r ∈ Icc 2 M, (1 : ℝ) / ((r : ℝ) - 1) +
        ∑ r ∈ Icc (M + 1) (q - 3), (1 : ℝ) / ((q : ℝ) - r - 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 2 (q - 3)) (fun r => r ≤ M), mul_add]
    apply add_le_add
    · rw [Finset.mul_sum]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (s := (Icc 2 (q - 3)).filter (fun r => r ≤ M)) (t := Icc 2 M) ?_ ?_)
      · apply Finset.sum_le_sum
        intro r hr
        simp only [mem_filter, mem_Icc] at hr
        have h1 : (2 : ℝ) ≤ r := by exact_mod_cast hr.1.1
        have h2 : (r : ℝ) - 1 ≤ (q : ℝ) - r - 2 := by
          have : 2 * r + 1 ≤ q := by omega
          have : (2 * r + 1 : ℝ) ≤ q := by exact_mod_cast this
          linarith
        rw [min_eq_left h2]
        apply le_of_eq; rw [mul_one_div, div_div]
      · intro r hr; simp only [mem_filter, mem_Icc] at hr ⊢; omega
      · intro r hr _
        simp only [mem_Icc] at hr
        have h1 : (2 : ℝ) ≤ r := by exact_mod_cast hr.1
        have : 0 < (r : ℝ) - 1 := by linarith
        positivity
    · rw [Finset.mul_sum]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (s := (Icc 2 (q - 3)).filter (fun r => ¬ r ≤ M)) (t := Icc (M + 1) (q - 3)) ?_ ?_)
      · apply Finset.sum_le_sum
        intro r hr
        simp only [mem_filter, mem_Icc, not_le] at hr
        have h3 : (r : ℝ) + 3 ≤ q := by exact_mod_cast (show r + 3 ≤ q by omega)
        have h2 : (q : ℝ) - r - 2 ≤ (r : ℝ) - 1 := by
          have : q ≤ 2 * r + 1 := by omega
          have : (q : ℝ) ≤ 2 * r + 1 := by exact_mod_cast this
          linarith
        rw [min_eq_right h2]
        apply le_of_eq; rw [mul_one_div, div_div]
      · intro r hr; simp only [mem_filter, mem_Icc, not_le] at hr ⊢; omega
      · intro r hr _
        simp only [mem_Icc] at hr
        have h3 : (r : ℝ) + 3 ≤ q := by exact_mod_cast (show r + 3 ≤ q by omega)
        have : 0 < (q : ℝ) - r - 2 := by linarith
        positivity
  rw [reindex_low, reindex_high] at hsplit
  have hA := harm_lt (M - 1)
  have hB := harm_lt (q - 3 - M)
  have hM1 : ((M - 1 : ℕ) : ℝ) + 1 ≤ (q : ℝ) / 2 := by
    have : 2 * (M - 1 + 1) ≤ q := by omega
    have : (2 * ((M - 1 : ℕ) + 1) : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hM2 : ((q - 3 - M : ℕ) : ℝ) + 1 ≤ (q : ℝ) / 2 := by
    have : 2 * (q - 3 - M + 1) ≤ q := by omega
    have : (2 * ((q - 3 - M : ℕ) + 1) : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hl1 : Real.log (((M - 1 : ℕ) : ℝ) + 1) ≤ Real.log q - Real.log 2 := by
    rw [← Real.log_div hq0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hM1
  have hl2 : Real.log (((q - 3 - M : ℕ) : ℝ) + 1) ≤ Real.log q - Real.log 2 := by
    rw [← Real.log_div hq0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hM2
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hl2' := Real.log_two_gt_d9
  have hsum : ∑ k ∈ Icc 1 (M - 1), (1 : ℝ) / k + ∑ k ∈ Icc 1 (q - 3 - M), (1 : ℝ) / k ≤
      2 * Real.log q := by linarith
  calc _ ≤ _ := hsplit
    _ ≤ (q : ℝ) / 2 * (2 * Real.log q) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = q * Real.log q := by ring

lemma sumG (q : ℕ) (X : ℝ) (hX : 0 < X) (hq : 1 ≤ q) :
    ∑ r ∈ range q, G q X r ≤ 4 * X + q * Real.log q := by
  rw [← Finset.sum_filter_add_sum_filter_not (range q) (fun r => 2 ≤ r ∧ r + 3 ≤ q)]
  have hgood : (range q).filter (fun r => 2 ≤ r ∧ r + 3 ≤ q) = Icc 2 (q - 3) := by
    ext r; simp only [mem_filter, mem_range, mem_Icc]; omega
  have h1 : ∑ r ∈ (range q).filter (fun r => 2 ≤ r ∧ r + 3 ≤ q), G q X r =
      ∑ r ∈ Icc 2 (q - 3), (q : ℝ) / (2 * min ((r : ℝ) - 1) ((q : ℝ) - r - 2)) := by
    rw [hgood]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [mem_Icc] at hr
    unfold G
    rw [if_pos (by omega)]
  have h2 : ∑ r ∈ (range q).filter (fun r => ¬ (2 ≤ r ∧ r + 3 ≤ q)), G q X r ≤ 4 * X := by
    have hsub : (range q).filter (fun r => ¬ (2 ≤ r ∧ r + 3 ≤ q)) ⊆ {0, 1, q - 2, q - 1} := by
      intro r hr
      simp only [mem_filter, mem_range] at hr
      simp only [mem_insert, mem_singleton]
      omega
    have hcard : ((range q).filter (fun r => ¬ (2 ≤ r ∧ r + 3 ≤ q))).card ≤ 4 :=
      le_trans (Finset.card_le_card hsub) (by
        apply le_trans (Finset.card_insert_le _ _)
        apply Nat.succ_le_succ
        apply le_trans (Finset.card_insert_le _ _)
        apply Nat.succ_le_succ
        apply le_trans (Finset.card_insert_le _ _)
        simp)
    have : ∑ r ∈ (range q).filter (fun r => ¬ (2 ≤ r ∧ r + 3 ≤ q)), G q X r =
        ∑ r ∈ (range q).filter (fun r => ¬ (2 ≤ r ∧ r + 3 ≤ q)), X := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [mem_filter] at hr
      unfold G
      rw [if_neg hr.2]
    rw [this, sum_const, nsmul_eq_mul]
    have : (((range q).filter (fun r => ¬ (2 ≤ r ∧ r + 3 ≤ q))).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    nlinarith
  rw [h1]
  have h3 := good_sum q hq
  linarith

/-- One block of length `q`. -/
lemma block (α : ℝ) (a : ℤ) (q : ℕ) (hD : Dioph α a q) {X : ℝ} (hX : 0 < X) (W : ℤ) :
    ∑ m ∈ Ioc (0 : ℤ) q, minK X (α * ((W + m : ℤ) : ℝ)) ≤ 4 * X + q * Real.log q := by
  obtain ⟨hq1, hgcd, hβ⟩ := hD
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  set A : ℤ := ⌊(q : ℝ) * α * W⌋ with hA
  set δ : ℝ := (q : ℝ) * α * W - A with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith [Int.floor_le ((q : ℝ) * α * W)]
  have hδ1 : δ < 1 := by rw [hδ]; linarith [Int.lt_floor_add_one ((q : ℝ) * α * W)]
  set β : ℝ := α - a / q with hβdef
  let rf : ℤ → ℕ := fun m => ((A + a * m) % (q : ℤ)).toNat
  have hR0 : ∀ m : ℤ, 0 ≤ (A + a * m) % (q : ℤ) := fun m => Int.emod_nonneg _ hqZ.ne'
  have hRq : ∀ m : ℤ, (A + a * m) % (q : ℤ) < q := fun m => Int.emod_lt_of_pos _ hqZ
  have hrf : ∀ m : ℤ, ((rf m : ℕ) : ℤ) = (A + a * m) % (q : ℤ) := fun m => Int.toNat_of_nonneg (hR0 m)
  -- pointwise domination
  have hdom : ∀ m ∈ Ioc (0 : ℤ) q, minK X (α * ((W + m : ℤ) : ℝ)) ≤ G q X (rf m) := by
    intro m hm
    simp only [mem_Ioc] at hm
    unfold G
    split_ifs with hgood
    · set R : ℤ := (A + a * m) % (q : ℤ)
      set S : ℤ := (A + a * m) / (q : ℤ)
      have hRS : R + q * S = A + a * m := Int.emod_add_mul_ediv _ _
      have hrR : ((rf m : ℕ) : ℝ) = (R : ℝ) := by exact_mod_cast hrf m
      have hRSr : (R : ℝ) + q * S = A + a * m := by exact_mod_cast hRS
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
      have hmq : (m : ℝ) ≤ q := by exact_mod_cast hm.2
      have hqβm : |(q : ℝ) * β * m| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_pos (by linarith : (0 : ℝ) < m)]
        have hβ' : |β| ≤ 1 / (q : ℝ) ^ 2 := by rw [hβdef]; exact hβ
        calc (q : ℝ) * |β| * m ≤ q * (1 / (q : ℝ) ^ 2) * q := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hβ' hq0.le) hmq (by linarith)
              positivity
          _ = 1 := by field_simp
      set v : ℝ := R + δ + q * β * m with hv
      have hθ : α * ((W + m : ℤ) : ℝ) = (S : ℝ) + v / q := by
        rw [hv]
        have hαβ : α = a / q + β := by rw [hβdef]; ring
        push_cast
        field_simp
        rw [hδ, hαβ]
        field_simp
        linear_combination (-1 : ℝ) * hRSr
      have hgood1 : (2 : ℝ) ≤ (rf m : ℕ) := by exact_mod_cast hgood.1
      have hgood2 : ((rf m : ℕ) : ℝ) + 3 ≤ q := by exact_mod_cast hgood.2
      rw [hrR] at hgood1 hgood2
      have hv1 : (R : ℝ) - 1 ≤ v := by rw [hv]; linarith [neg_abs_le ((q : ℝ) * β * m)]
      have hv2 : v ≤ (R : ℝ) + 2 := by rw [hv]; linarith [le_abs_self ((q : ℝ) * β * m)]
      have hy1 : -1 / 2 ≤ v / q := by rw [le_div_iff₀ hq0]; linarith
      have hy2 : v / q ≤ 3 / 2 := by rw [div_le_iff₀ hq0]; linarith
      have hlow := nint_lower hy1 hy2
      set e : ℝ := min ((R : ℝ) - 1) ((q : ℝ) - R - 2) with he
      have he1 : 1 ≤ e := le_min (by linarith) (by linarith)
      have hel : e / q ≤ nint (α * ((W + m : ℤ) : ℝ)) := by
        rw [hθ, nint_int_add]
        refine le_trans ?_ hlow
        apply le_min
        · apply le_trans _ (le_abs_self _)
          rw [div_le_div_iff_of_pos_right hq0]
          exact le_trans (min_le_left _ _) hv1
        · apply le_trans _ (neg_le_abs _)
          rw [show -(v / q - 1) = ((q : ℝ) - v) / q by rw [neg_sub, sub_div, div_self hq0.ne']]
          rw [div_le_div_iff_of_pos_right hq0]
          exact le_trans (min_le_right _ _) (by linarith)
      have := minK_le_inv (X := X) (by positivity : 0 < e / q) hel
      rw [hrR]
      calc minK X (α * ((W + m : ℤ) : ℝ)) ≤ 1 / (2 * (e / q)) := this
        _ = (q : ℝ) / (2 * e) := by field_simp
    · exact minK_le_X _ _
  -- injectivity
  have hinj : Set.InjOn rf (Ioc (0 : ℤ) q) := by
    intro m1 hm1 m2 hm2 heq
    simp only [coe_Ioc, Set.mem_Ioc] at hm1 hm2
    have h1 : (A + a * m1) % (q : ℤ) = (A + a * m2) % (q : ℤ) := by
      rw [← hrf m1, ← hrf m2, heq]
    have hdvd : (q : ℤ) ∣ a * (m1 - m2) := by
      have e1 := Int.emod_add_mul_ediv (A + a * m1) q
      have e2 := Int.emod_add_mul_ediv (A + a * m2) q
      exact ⟨(A + a * m1) / q - (A + a * m2) / q, by rw [h1] at e1; linarith⟩
    have hg : Int.gcd (q : ℤ) a = 1 := by rw [Int.gcd_comm]; exact hgcd
    have hd2 : (q : ℤ) ∣ m1 - m2 := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hg
    have := Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; constructor <;> omega)
    omega
  calc ∑ m ∈ Ioc (0 : ℤ) q, minK X (α * ((W + m : ℤ) : ℝ))
      ≤ ∑ m ∈ Ioc (0 : ℤ) q, G q X (rf m) := Finset.sum_le_sum hdom
    _ = ∑ r ∈ (Ioc (0 : ℤ) q).image rf, G q X r := (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ range q, G q X r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro r hr
          simp only [mem_image] at hr
          obtain ⟨m, _, rfl⟩ := hr
          simp only [mem_range]
          have := hrf m
          have := hRq m
          omega
        · intro r _ _; exact G_nonneg hX r
    _ ≤ 4 * X + q * Real.log q := sumG q X hX hq1

lemma sum_blocks (f : ℤ → ℝ) (Z : ℤ) (q : ℕ) (N : ℕ) :
    ∑ n ∈ Ioc Z (Z + (N : ℤ) * q), f n = ∑ b ∈ range N, ∑ m ∈ Ioc (0 : ℤ) q, f (Z + b * q + m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    have hu : Ioc Z (Z + ((N + 1 : ℕ) : ℤ) * q) = Ioc Z (Z + (N : ℤ) * q) ∪ Ioc (Z + (N : ℤ) * q) (Z + ((N + 1 : ℕ) : ℤ) * q) := by
      rw [Finset.Ioc_union_Ioc_eq_Ioc] <;> push_cast <;> nlinarith [(Int.natCast_nonneg q), (Int.natCast_nonneg N)]
    have hd : Disjoint (Ioc Z (Z + (N : ℤ) * q)) (Ioc (Z + (N : ℤ) * q) (Z + ((N + 1 : ℕ) : ℤ) * q)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [mem_Ioc] at h1 h2
      omega
    rw [hu, Finset.sum_union hd]
    congr 1
    apply Finset.sum_nbij' (fun n => n - (Z + N * q)) (fun m => Z + N * q + m)
    · intro n hn; simp only [mem_Ioc] at hn ⊢; push_cast at hn; constructor <;> linarith
    · intro m hm; simp only [mem_Ioc] at hm ⊢; push_cast; constructor <;> linarith
    · intro n _; ring
    · intro m _; ring
    · intro n _; congr 1; ring

theorem wc_lemma2 : WCLemma2 := by
  intro α a q hD X hX Y Z hY
  have hq1 := hD.1
  set N := Y / q + 1 with hN
  have hYN : (Y : ℤ) ≤ (N : ℤ) * q := by
    have := Nat.lt_div_mul_add (a := Y) (b := q) (by omega)
    have h2 : Y ≤ N * q := by rw [hN, add_mul, one_mul]; omega
    exact_mod_cast h2
  have hsub : Ioc Z (Z + Y) ⊆ Ioc Z (Z + (N : ℤ) * q) := by
    intro n hn; simp only [mem_Ioc] at hn ⊢; constructor <;> linarith [hn.1, hn.2]
  have h1 : ∑ n ∈ Ioc Z (Z + Y), minK X (α * n) ≤ ∑ n ∈ Ioc Z (Z + (N : ℤ) * q), minK X (α * n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => minK_nonneg hX _)
  rw [sum_blocks (fun n : ℤ => minK X (α * n))] at h1
  have h2 : ∑ b ∈ range N, ∑ m ∈ Ioc (0 : ℤ) q, minK X (α * ((Z + b * q + m : ℤ) : ℝ)) ≤
      ∑ b ∈ range N, (4 * X + q * Real.log q) := by
    apply Finset.sum_le_sum
    intro b _
    exact block α a q hD hX (Z + b * q)
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have hlog : 0 ≤ (q : ℝ) * Real.log q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have := Real.log_nonneg this
    positivity
  have hNc : (N : ℝ) = ((Y / q : ℕ) : ℝ) + 1 := by rw [hN]; push_cast; ring
  calc ∑ n ∈ Ioc Z (Z + Y), minK X (α * n) ≤ _ := h1
    _ ≤ (N : ℝ) * (4 * X + q * Real.log q) := h2
    _ ≤ (N : ℝ) * (5 * X + q * Real.log q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = (((Y / q : ℕ) : ℝ) + 1) * (5 * X + q * Real.log q) := by rw [hNc]

end

end Sol_LL_Decomp1543a_wc

open LL_Decomp1543a in
theorem solution : WCLemma2 := Sol_LL_Decomp1543a_wc.wc_lemma2
