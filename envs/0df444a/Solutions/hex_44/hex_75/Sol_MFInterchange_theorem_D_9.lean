-- Prove2me | solution 1 for MFInterchange.theorem_D_9
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:24:46.750236+00:00
-- url     : https://prove2.me/submissions/ac6840c1-c858-4cc5-9182-ec535c9b828a

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_8c.hex_11.Thm_MFInterchange_lemma_D_4
import Theorems.hex_2d.hex_31.Thm_MFInterchange_lemma_D_5
import Theorems.hex_0f.hex_dd.Thm_MFInterchange_lemma_D_8
import Theorems.hex_82.hex_6f.Thm_MFInterchange_corollary_C_4
import Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
import Theorems.hex_c3.hex_83.Thm_MFInterchange_chain_gap_eq_sector_gap
import Theorems.hex_f6.hex_56.Thm_MarkovGap_matGap_ge_of_center_paths

open Matrix Filter Topology MFInterchange

namespace D9Aux

lemma orderedSimplex_compact (d : ℕ) : IsCompact (orderedSimplex d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : orderedSimplex d = (⋂ i : Fin d, ⋂ j : Fin d, {x : Fin d → ℝ | i ≤ j → x j ≤ x i}) ∩
        ((⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1}) := by
      ext x
      simp only [orderedSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun i j hij => h1 hij, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun i j hij => h1 i j hij, h2, h3⟩
    rw [h1]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_) ?_)
    · have : {x : Fin d → ℝ | i ≤ j → x j ≤ x i} =
          if i ≤ j then {x | x j ≤ x i} else Set.univ := by
        split_ifs with h <;> ext x <;> simp [h]
      rw [this]; split_ifs
      · exact isClosed_le (continuous_apply j) (continuous_apply i)
      · exact isClosed_univ
    · exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨-, hnn, hs⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have := Finset.single_le_sum (f := x) (fun j _ => hnn j) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]; linarith

lemma exists_localMax (d : ℕ) (hd : 1 ≤ d) (β : ℝ) : ∃ m, m ∈ localMaxSet d β := by
  have hne : (orderedSimplex d).Nonempty := by
    refine ⟨unif d, fun i j _ => le_rfl, fun i => by unfold unif; positivity, ?_⟩
    simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  have hcont : ContinuousOn (Fβ β) (orderedSimplex d) := by
    apply Continuous.continuousOn
    unfold Fβ entropy
    exact (continuous_const.mul (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2)).add
      (continuous_finset_sum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i))
  obtain ⟨m, hm, hmax⟩ := (orderedSimplex_compact d).exists_isMaxOn hne hcont
  exact ⟨m, hm, hmax.localize⟩

end D9Aux

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β →
      (β < βmin d ∨ (d : ℝ) < β) → ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
        DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) ∧
        (((n : ℝ) ^ (-(c * (d : ℝ) ^ 2)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) := by
  refine ⟨8, by norm_num, ?_⟩
  intro d hd β hβ hreg
  obtain ⟨m, hm⟩ := D9Aux.exists_localMax d (by omega) β
  obtain ⟨C, hC⟩ := lemma_D_8 d hd β hβ hreg m hm
  set A0 : ℝ := Real.exp (β * ((d : ℝ) - 1)) * Real.exp C with hA0
  set K : ℝ := 2 * A0 * (d : ℝ) ^ 2 * Real.exp (2 * β) with hK
  refine ⟨max (max (14 * (d - 1)) d) (max ⌈K⌉₊ 2), ?_⟩
  intro G n hn
  have hn14 : 14 * (d - 1) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnd : d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnK : ⌈K⌉₊ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨chain_gap_eq_sector_gap d n (by omega) hn2 G β hβ, ?_⟩
  set x : ℝ := (n : ℝ) with hx
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hn2
  have hx0 : 0 < x := by linarith
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hxd : (d : ℝ) ≤ x := by rw [hx]; exact_mod_cast hnd
  have hKx : K ≤ x := (Nat.le_ceil K).trans (by rw [hx]; exact_mod_cast hnK)
  obtain ⟨-, hreal, hoff, hrow, hpos, hsum, hrev⟩ := corollary_3_4 d n (by omega) hn2 G β hβ
  obtain ⟨lamm, -, hpaths⟩ := hC n hn14
  set card : ℕ := Fintype.card (Omega d n) with hcard
  set R : ℝ := Real.exp (β * ((d : ℝ) - 1)) * (x + 1) ^ d * (x + d) ^ (d * (d - 1)) *
    Real.exp (7 * ((d : ℝ) - 1) * Real.log x + C) with hR
  set r : ℝ := Real.exp (-2 * β) / (d : ℝ) ^ 2 with hr
  have hRpos : 0 < R := by positivity
  have hrpos : 0 < r := by positivity
  have hpath : ∀ y : Omega d n, ∃ ℓ ≤ card, ∃ η : ℕ → Omega d n, η 0 = y ∧ η ℓ = lamm ∧
      ∀ t < ℓ, piβ β y ≤ R * piβ β (η t) ∧ r ≤ (chain G β n (η t) (η (t + 1))).re := by
    intro y
    obtain ⟨ℓ, η, h0, hl, hlegal, hdist, hF⟩ := hpaths y
    have hℓ : ℓ ≤ card := by
      have hinj : Function.Injective (fun i : Fin (ℓ + 1) => η i) := by
        intro i j hij
        exact Fin.ext (hdist i (by omega) j (by omega) hij)
      have := Fintype.card_le_of_injective _ hinj
      simp at this; omega
    refine ⟨ℓ, hℓ, η, h0, hl, fun t ht => ⟨?_, ?_⟩⟩
    · have h4 := corollary_C_4 d n (by omega) hn2 β hβ y (η t)
      refine h4.trans ?_
      rw [hR]
      have hFt := hF t ht.le
      have hexp : Real.exp (n * (Fβ β (xOf y) - Fβ β (xOf (η t)))) ≤
          Real.exp (7 * ((d : ℝ) - 1) * Real.log x + C) := by
        rw [Real.exp_le_exp]
        have := (sub_le_iff_le_add.1 hFt)
        rw [← hx] at this ⊢
        have h' : Fβ β (xOf y) - Fβ β (xOf (η t)) ≤ (7 * ((d : ℝ) - 1) * Real.log x + C) / x := by
          linarith
        rw [le_div_iff₀ hx0] at h'
        linarith
      rw [← hx]
      have hpi := (hpos (η t)).le
      have : 0 ≤ Real.exp (β * ((d : ℝ) - 1)) * (x + 1) ^ d * (x + d) ^ (d * (d - 1)) := by
        positivity
      calc Real.exp (β * ((d : ℝ) - 1)) * (x + 1) ^ d * (x + d) ^ (d * (d - 1)) *
            Real.exp (x * (Fβ β (xOf y) - Fβ β (xOf (η t)))) * piβ β (η t)
          ≤ Real.exp (β * ((d : ℝ) - 1)) * (x + 1) ^ d * (x + d) ^ (d * (d - 1)) *
            Real.exp (7 * ((d : ℝ) - 1) * Real.log x + C) * piβ β (η t) := by gcongr
        _ = _ := by ring
    · have hne : η t ≠ η (t + 1) := by
        intro h; have := hdist t (by omega) (t + 1) (by omega) h; omega
      exact (lemma_D_5 d hd G β hβ n hnd (η t) (η (t + 1)) hne (hlegal t ht)).1
  have hgap := MarkovGap.matGap_ge_of_center_paths (chain G β n) (piβ β) hreal hoff hrow hpos
    hsum hrev lamm card R r hRpos hrpos hpath
  refine le_trans ?_ hgap
  rw [EReal.coe_le_coe_iff]
  -- analytic estimate
  obtain ⟨hcardle, -, -⟩ := lemma_D_4 d n hd hn2
  have hcardR : (card : ℝ) ≤ (x + 1) ^ (d - 1) := by
    rw [hx]; exact_mod_cast hcardle
  have hcard1 : (1 : ℝ) ≤ card := by
    have : 0 < card := Fintype.card_pos_iff.2 ⟨lamm⟩
    exact_mod_cast this
  have h1 : x + 1 ≤ x ^ 2 := by nlinarith
  have h2 : x + d ≤ x ^ 2 := by nlinarith
  have hlog : Real.exp (7 * ((d : ℝ) - 1) * Real.log x + C) = x ^ (7 * (d - 1)) * Real.exp C := by
    rw [Real.exp_add]
    congr 1
    have : 7 * ((d : ℝ) - 1) = ((7 * (d - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ d by omega)]; ring
    rw [this, Real.exp_nat_mul, Real.exp_log hx0]
  set E : ℕ := 2 * d + 2 * (d * (d - 1)) + 7 * (d - 1) + 6 * (d - 1) with hE
  have hbound : 2 * R * card * (card : ℝ) ^ 2 ≤ 2 * A0 * x ^ E := by
    rw [hR, hlog, hA0]
    have hc3 : (card : ℝ) * (card : ℝ) ^ 2 ≤ (x ^ 2) ^ (3 * (d - 1)) := by
      have : (card : ℝ) ≤ (x ^ 2) ^ (d - 1) :=
        hcardR.trans (pow_le_pow_left₀ (by linarith) h1 _)
      calc (card : ℝ) * (card : ℝ) ^ 2 ≤ (x ^ 2) ^ (d - 1) * ((x ^ 2) ^ (d - 1)) ^ 2 := by
            gcongr
        _ = (x ^ 2) ^ (3 * (d - 1)) := by ring
    have ha : (x + 1) ^ d ≤ (x ^ 2) ^ d := pow_le_pow_left₀ (by linarith) h1 _
    have hb : (x + d) ^ (d * (d - 1)) ≤ (x ^ 2) ^ (d * (d - 1)) :=
      pow_le_pow_left₀ (by positivity) h2 _
    have hxE : x ^ E = (x ^ 2) ^ d * (x ^ 2) ^ (d * (d - 1)) * x ^ (7 * (d - 1)) *
        (x ^ 2) ^ (3 * (d - 1)) := by
      rw [hE]; simp only [← pow_mul, ← pow_add]; congr 1; ring
    rw [hxE]
    have e1 : 0 ≤ Real.exp (β * ((d : ℝ) - 1)) := (Real.exp_pos _).le
    calc 2 * (Real.exp (β * ((d : ℝ) - 1)) * (x + 1) ^ d * (x + d) ^ (d * (d - 1)) *
          (x ^ (7 * (d - 1)) * Real.exp C)) * card * (card : ℝ) ^ 2
        = 2 * Real.exp (β * ((d : ℝ) - 1)) * Real.exp C * (x + 1) ^ d *
          (x + d) ^ (d * (d - 1)) * x ^ (7 * (d - 1)) * ((card : ℝ) * (card : ℝ) ^ 2) := by ring
      _ ≤ 2 * Real.exp (β * ((d : ℝ) - 1)) * Real.exp C * (x ^ 2) ^ d *
          (x ^ 2) ^ (d * (d - 1)) * x ^ (7 * (d - 1)) * (x ^ 2) ^ (3 * (d - 1)) := by gcongr
      _ = _ := by ring
  have hE8 : E + 1 ≤ 8 * d ^ 2 := by
    rw [hE]
    have h3 : 3 ≤ d := hd
    zify [show 1 ≤ d by omega]
    nlinarith
  have hpowE : x ^ (E + 1) ≤ x ^ (8 * d ^ 2) := pow_le_pow_right₀ (by linarith) hE8
  have hrpow : x ^ (-((8 : ℝ) * (d : ℝ) ^ 2)) = (x ^ (8 * d ^ 2))⁻¹ := by
    rw [Real.rpow_neg hx0.le,
      show (8 : ℝ) * (d : ℝ) ^ 2 = ((8 * d ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  change x ^ (-((8 : ℝ) * (d : ℝ) ^ 2)) ≤ _
  rw [hrpow]
  have hden : 0 < 2 * R * (card : ℝ) * (card : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hden, inv_mul_le_iff₀ (by positivity)]
  -- 2 R c^3 ≤ x^{8d²} * r
  have hKdef : 2 * A0 = K * r := by
    have : Real.exp (2 * β) * Real.exp (-2 * β) = 1 := by rw [← Real.exp_add]; simp
    have hd0 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    have e : K * r = 2 * A0 * (Real.exp (2 * β) * Real.exp (-2 * β)) *
        ((d : ℝ) ^ 2 / (d : ℝ) ^ 2) := by rw [hK, hr]; ring
    rw [e, this, div_self hd0]; ring
  calc 2 * R * (card : ℝ) * (card : ℝ) ^ 2 ≤ 2 * A0 * x ^ E := hbound
    _ = r * (K * x ^ E) := by rw [hKdef]; ring
    _ ≤ r * (x * x ^ E) := by gcongr
    _ = r * x ^ (E + 1) := by ring
    _ ≤ r * x ^ (8 * d ^ 2) := by gcongr
    _ = x ^ (8 * d ^ 2) * r := by ring
