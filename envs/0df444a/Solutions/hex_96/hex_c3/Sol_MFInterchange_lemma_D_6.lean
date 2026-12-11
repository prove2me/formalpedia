-- Prove2me | solution 1 for MFInterchange.lemma_D_6
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:16:22.910189+00:00
-- url     : https://prove2.me/submissions/854d13da-2d4a-438f-8b72-be370aafa795

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_8c.hex_11.Thm_MFInterchange_lemma_D_4
import Theorems.hex_2d.hex_31.Thm_MFInterchange_lemma_D_5
import Theorems.hex_e5.hex_d6.Thm_MFInterchange_lemma_C_5
import Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
import Theorems.hex_eb.hex_2b.Thm_MarkovGap_matGap_ge_of_paths

open Matrix Filter Topology MFInterchange

theorem solution (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- free-energy bounds
  have hF0 : F0 d β ≤ β / 2 + d := by
    unfold F0
    apply Real.sSup_le
    · rintro _ ⟨x, ⟨-, hnn, hs1⟩, rfl⟩
      unfold Fβ entropy
      have hx1 : ∀ i, x i ≤ 1 := fun i => by
        have := Finset.single_le_sum (f := x) (fun j _ => hnn j) (Finset.mem_univ i)
        linarith
      have hsq : ∑ i, x i ^ 2 ≤ 1 := by
        calc ∑ i, x i ^ 2 ≤ ∑ i, x i :=
              Finset.sum_le_sum fun i _ => by nlinarith [hnn i, hx1 i]
          _ = 1 := hs1
      have hent : ∑ i, Real.negMulLog (x i) ≤ d := by
        calc ∑ i, Real.negMulLog (x i) ≤ ∑ _i : Fin d, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ =>
                (Real.negMulLog_le_one_sub_self (hnn i)).trans (by linarith [hnn i])
          _ = d := by simp
      nlinarith
    · positivity
  have hF : ∀ (n : ℕ) (lam : Omega d n), 0 ≤ Fβ β (xOf lam) := by
    intro n lam
    unfold Fβ entropy
    have hrow : ∀ i, rows lam i ≤ n := by
      intro i
      unfold rows
      rw [YoungDiagram.rowLen_eq_card]
      calc ((lam : YoungDiagram).row i).card ≤ (lam : YoungDiagram).cells.card :=
            Finset.card_filter_le _ _
        _ = n := lam.2.1
    refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (Finset.sum_nonneg fun i _ => ?_)
    apply Real.negMulLog_nonneg
    · unfold xOf; positivity
    · unfold xOf
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hrow i
  obtain ⟨c, hc, hC5⟩ := lemma_C_5 d (by omega) β hβ
  set k : ℕ := ⌈c⌉₊ + 2 with hk
  set K : ℝ := 4 * (d : ℝ) ^ 2 * Real.exp (2 * β) with hK
  have hKpos : 0 < K := by positivity
  have hev := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / K by positivity))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hev
  refine ⟨β / 2 + d + 1, by positivity, max (max ⌈a⌉₊ d) 2, ?_⟩
  intro G n hn
  have hna : a ≤ n := by
    have : ⌈a⌉₊ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    exact (Nat.le_ceil a).trans (by exact_mod_cast this)
  have hnd : d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  set x : ℝ := (n : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast (show 1 ≤ n by omega)
  have hx0 : 0 < x := by linarith
  obtain ⟨-, hreal, hoff, hrow, hpos, hsum, hrev⟩ := corollary_3_4 d n (by omega) hn2 G β hβ
  -- uniform lower bound on π
  set P : ℝ := x ^ (-c) * Real.exp (-(x * (β / 2 + d))) with hP
  have hπ : ∀ lam : Omega d n, P ≤ piβ β lam := by
    intro lam
    refine le_trans ?_ (hC5 n hn2 lam).1
    rw [hP]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have := hF n lam
    nlinarith
  set w : ℝ := P * (Real.exp (-2 * β) / (d : ℝ) ^ 2) with hw
  have hwpos : 0 < w := by positivity
  have hpath : ∀ i j : Omega d n, ∃ ℓ ≤ 2 * n, ∃ η : ℕ → Omega d n, η 0 = i ∧ η ℓ = j ∧
      ∀ t < ℓ, w ≤ piβ β (η t) * (chain G β n (η t) (η (t + 1))).re := by
    intro i j
    obtain ⟨-, -, hp⟩ := lemma_D_4 d n hd hn2
    obtain ⟨ℓ, η, hℓ, h0, hl, hst⟩ := hp i j
    refine ⟨ℓ, hℓ, η, h0, hl, fun t ht => ?_⟩
    obtain ⟨hne, hadj⟩ := hst t ht
    have hr := (lemma_D_5 d hd G β hβ n hnd (η t) (η (t + 1)) hne hadj).1
    exact mul_le_mul (hπ _) hr (by positivity) (hpos _).le
  have hgap := MarkovGap.matGap_ge_of_paths (chain G β n) (piβ β) hreal hoff hrow hpos hsum
    hrev (2 * n) w hwpos hpath
  refine le_trans ?_ hgap
  rw [EReal.coe_le_coe_iff]
  push_cast
  rw [← hx]
  -- the analytic estimate
  have hxk := ha x hna
  have hpowc : x ^ c ≤ x ^ (⌈c⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil c)
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
  have hE : Real.exp (-((β / 2 + d + 1) * x)) =
      Real.exp (-(x * (β / 2 + d))) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have hT : w / (2 * x) ^ 2 = Real.exp (-(x * (β / 2 + d))) *
      (Real.exp (-2 * β) / (x ^ c * (d : ℝ) ^ 2 * (2 * x) ^ 2)) := by
    rw [hw, hP, Real.rpow_neg hx0.le]
    field_simp
  rw [hE, hT]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hden : 0 < x ^ c * (d : ℝ) ^ 2 * (2 * x) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hxkk : x ^ k = x ^ (⌈c⌉₊ : ℕ) * x ^ 2 := by rw [hk, pow_add]
  have h1 : Real.exp (-x) * (x ^ c * (d : ℝ) ^ 2 * (2 * x) ^ 2) ≤
      Real.exp (-x) * (4 * (d : ℝ) ^ 2 * x ^ k) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [hxkk]
    have : 0 ≤ (d : ℝ) ^ 2 * x ^ 2 := by positivity
    nlinarith
  have h2 : x ^ k * Real.exp (-x) * K < 1 := by
    have := (lt_div_iff₀ hKpos).1 hxk
    linarith
  have h3 : Real.exp (-x) * (4 * (d : ℝ) ^ 2 * x ^ k) * Real.exp (2 * β) < 1 := by
    rw [hK] at h2; linarith [h2]
  have h4 : Real.exp (2 * β) * Real.exp (-2 * β) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 : Real.exp (-x) * (4 * (d : ℝ) ^ 2 * x ^ k) ≤ Real.exp (-2 * β) := by
    have hpos2 : 0 < Real.exp (2 * β) := Real.exp_pos _
    have := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-2 * β))
    rw [mul_assoc, h4, mul_one, one_mul] at this
    exact this.le
  linarith
