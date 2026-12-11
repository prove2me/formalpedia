-- Prove2me | solution 1 for MFInterchange.theorem_D_7
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:40:13.610662+00:00
-- url     : https://prove2.me/submissions/38e69806-0970-4232-bcdb-1ffaa46cd48b

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_8c.hex_11.Thm_MFInterchange_lemma_D_4
import Theorems.hex_2d.hex_31.Thm_MFInterchange_lemma_D_5
import Theorems.hex_96.hex_c3.Thm_MFInterchange_lemma_D_6
import Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
import Theorems.hex_97.hex_08.Thm_MarkovGap_matGap_le_bottleneck_ratio
import Theorems.hex_a2.hex_d3.Thm_MFInterchange_metastable_bottleneck

open Matrix Filter Topology MFInterchange

theorem solution (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (h₁ : βmin d < β)
    (h₂ : β < d) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) ∧
      DaviesMFHeis.matGap (chain G β n) ≤ ((Real.exp (-(c * n)) : ℝ) : EReal) := by
  -- `β_min(d) ≥ 0`, hence `β > 0`
  have hmin : 0 ≤ βmin d := by
    unfold βmin
    apply Real.sInf_nonneg
    rintro x ⟨r, hr, rfl⟩
    have hr' : (1 : ℝ) < r := hr
    unfold βd
    apply mul_nonneg
    · apply div_nonneg
      · have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      · linarith
    · exact Real.log_nonneg hr'.le
  have hβ : 0 < β := lt_of_le_of_lt hmin h₁
  obtain ⟨C₀, -, N₀, hlow⟩ := lemma_D_6 d hd β hβ
  obtain ⟨c, hc, N₁, hbot⟩ := metastable_bottleneck d hd β h₁ h₂
  refine ⟨c, max C₀ (c + 1), hc, lt_of_lt_of_le (by linarith) (le_max_right _ _),
    max (max N₀ N₁) d, ?_⟩
  intro G n hn
  have hn₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnd : d ≤ n := le_trans (le_max_right _ _) hn
  have hn₂ : 2 ≤ n := by omega
  constructor
  · -- lower bound: Lemma D.6 with the (possibly enlarged) constant
    refine le_trans ?_ (hlow G n hn₀)
    rw [EReal.coe_le_coe_iff, Real.exp_le_exp]
    have : C₀ * (n : ℝ) ≤ max C₀ (c + 1) * n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
    linarith
  · -- upper bound: bottleneck ratio of the metastable set
    obtain ⟨S, hS, hSc, hQ⟩ := hbot G n hn₁
    obtain ⟨-, hreal, hoff, hrow, hpos, hsum, hrev⟩ :=
      corollary_3_4 d n (by omega) hn₂ G β hβ
    have hirr : ∀ i j : Omega d n,
        Relation.ReflTransGen (fun a b => 0 < (chain G β n a b).re) i j := by
      intro i j
      obtain ⟨-, -, hpath⟩ := lemma_D_4 d n hd hn₂
      obtain ⟨ℓ, η, -, h0, hℓ, hstep⟩ := hpath i j
      have key : ∀ k, k ≤ ℓ →
          Relation.ReflTransGen (fun a b => 0 < (chain G β n a b).re) i (η k) := by
        intro k
        induction k with
        | zero => intro _; rw [h0]
        | succ k ih =>
          intro hk
          obtain ⟨hne, hadj⟩ := hstep k (by omega)
          have hrate := (lemma_D_5 d hd G β hβ n hnd (η k) (η (k + 1)) hne hadj).1
          have hpos' : 0 < Real.exp (-2 * β) / (d : ℝ) ^ 2 := by
            apply div_pos (Real.exp_pos _)
            have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
            positivity
          exact (ih (by omega)).tail (lt_of_lt_of_le hpos' hrate)
      rw [← hℓ]
      exact key ℓ le_rfl
    refine le_trans
      (MarkovGap.matGap_le_bottleneck_ratio (chain G β n) (piβ β) hreal hoff hrow hpos hsum
        hrev hirr S hS hSc) ?_
    rw [EReal.coe_le_coe_iff]
    have hA : 0 < ∑ i ∈ S, piβ β i := Finset.sum_pos (fun i _ => hpos i) hS
    have hB : 0 < ∑ i ∈ Sᶜ, piβ β i := Finset.sum_pos (fun i _ => hpos i) hSc
    rw [div_le_iff₀ (mul_pos hA hB)]
    exact hQ
