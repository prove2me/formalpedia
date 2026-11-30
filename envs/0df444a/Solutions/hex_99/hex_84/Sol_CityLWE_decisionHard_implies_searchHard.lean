-- Prove2me | solution 1 for CityLWE.decisionHard_implies_searchHard
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T21:28:38.926578+00:00
-- url     : https://prove2.me/submissions/fd498473-f09a-4f7d-966c-f2db17529280

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
import Theorems.hex_ab.hex_16.Thm_CityLWE_agreement_test_advantage
open QAlgorithms.Complexity PPSLattice CityLWE

private lemma negl_add {f g : ℕ → ℝ} (hf : NoisyOWMPC.Negligible f)
    (hg : NoisyOWMPC.Negligible g) : NoisyOWMPC.Negligible (fun t => f t + g t) := by
  refine ⟨fun t => add_nonneg (hf.1 t) (hg.1 t), fun c hc => ?_⟩
  obtain ⟨T₁, hT₁⟩ := hf.2 (c + 1) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hg.2 (c + 1) (by linarith)
  refine ⟨max (max T₁ T₂) 2, fun t ht => ?_⟩
  have h1 : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have h2 : T₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have h3 : (2 : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_right _ _) ht
  have htpos : (0 : ℝ) < t := by linarith
  have hsplit : (t : ℝ) ^ (-(c + 1)) = (t : ℝ) ^ (-c) * (t : ℝ)⁻¹ := by
    rw [show -(c + 1) = -c + (-1 : ℝ) by ring, Real.rpow_add htpos, Real.rpow_neg_one]
  have hpos : (0 : ℝ) ≤ (t : ℝ) ^ (-c) := Real.rpow_nonneg htpos.le _
  have hinv : (t : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
  calc f t + g t ≤ (t : ℝ) ^ (-(c + 1)) + (t : ℝ) ^ (-(c + 1)) := add_le_add (hT₁ t h1) (hT₂ t h2)
    _ = 2 * ((t : ℝ) ^ (-c) * (t : ℝ)⁻¹) := by rw [hsplit]; ring
    _ ≤ 2 * ((t : ℝ) ^ (-c) * (1 / 2)) := by gcongr
    _ = (t : ℝ) ^ (-c) := by ring

private lemma negl_sqrt {f : ℕ → ℝ} (hf : NoisyOWMPC.Negligible f) :
    NoisyOWMPC.Negligible (fun t => Real.sqrt (f t)) := by
  refine ⟨fun t => Real.sqrt_nonneg _, fun c hc => ?_⟩
  obtain ⟨T, hT⟩ := hf.2 (2 * c) (by linarith)
  refine ⟨T, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc Real.sqrt (f t) ≤ Real.sqrt ((t : ℝ) ^ (-(2 * c))) := Real.sqrt_le_sqrt (hT t ht)
    _ = (t : ℝ) ^ (-c) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0]; congr 1; ring

private lemma negl_two_pow : NoisyOWMPC.Negligible (fun t => 1 / (2 : ℝ) ^ t) := by
  refine ⟨fun t => by positivity, fun c hc => ?_⟩
  set k : ℕ := ⌈c⌉₊
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨max T 1, fun t ht => ?_⟩
  have hTt : T ≤ t := le_trans (le_max_left _ _) ht
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_right _ _) ht
  have htpos : (0 : ℝ) < t := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hk : (t : ℝ) ^ k ≤ (2 : ℝ) ^ t := by
    have := hT t hTt
    rwa [div_le_one h2pos] at this
  have hck : (t : ℝ) ^ c ≤ (t : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil c)
  rw [Real.rpow_natCast] at hck
  have hcpos : (0 : ℝ) < (t : ℝ) ^ c := Real.rpow_pos_of_pos htpos c
  rw [Real.rpow_neg htpos.le, inv_eq_one_div]
  exact one_div_le_one_div_of_le hcpos (le_trans hck hk)

private lemma negl_of_le {p g : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (T : ℕ)
    (hle : ∀ t ≥ T, p t ≤ g t) (hg : NoisyOWMPC.Negligible g) : NoisyOWMPC.Negligible p := by
  refine ⟨hp, fun c hc => ?_⟩
  obtain ⟨T', hT'⟩ := hg.2 c hc
  exact ⟨max T T', fun t ht =>
    le_trans (hle t (le_trans (le_max_left _ _) ht)) (hT' t (le_trans (le_max_right _ _) ht))⟩

/-- From `N/(N-1) (p - 1/N)^2 - 2^{-t} ≤ a` with `N ≥ 2^t ≥ 2` we get
`p ≤ 2^{-t} + √(a + 2^{-t})`. -/
private lemma search_le (t : ℕ) (ht : 1 ≤ t) (Q p a : ℝ) (hQ : 2 ≤ Q)
    (h : Q ^ t / (Q ^ t - 1) * (p - 1 / Q ^ t) ^ 2 - 1 / (2 : ℝ) ^ t ≤ a) :
    p ≤ 1 / (2 : ℝ) ^ t + Real.sqrt (a + 1 / (2 : ℝ) ^ t) := by
  have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hN : (2 : ℝ) ^ t ≤ Q ^ t := pow_le_pow_left₀ (by norm_num) hQ t
  have hNpos : (0 : ℝ) < Q ^ t - 1 := by linarith
  have hratio : (1 : ℝ) ≤ Q ^ t / (Q ^ t - 1) := by
    rw [le_div_iff₀ hNpos]; linarith
  have hsq : (p - 1 / Q ^ t) ^ 2 ≤ a + 1 / (2 : ℝ) ^ t := by
    have : (p - 1 / Q ^ t) ^ 2 ≤ Q ^ t / (Q ^ t - 1) * (p - 1 / Q ^ t) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hratio
    linarith
  have habs := Real.abs_le_sqrt hsq
  have hinv : 1 / Q ^ t ≤ 1 / (2 : ℝ) ^ t :=
    one_div_le_one_div_of_le (by positivity) hN
  have := le_abs_self (p - 1 / Q ^ t)
  linarith

theorem solution (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n))) :
    DecisionHard id q χ → SearchHard id q χ := by
  intro hD m hm S hS
  obtain ⟨m', hm', D, hDv, hbound⟩ :=
    agreement_test_advantage q hq_time hq_prime hq_poly χ m hm S hS
  have hadv : NoisyOWMPC.Negligible
      (fun t => decisionAdvantage (q t) t (m' t) t (χ t) D) := hD m' hm' D hDv
  have hg := negl_add negl_two_pow (negl_sqrt (negl_add hadv negl_two_pow))
  refine negl_of_le (fun t => ENNReal.toReal_nonneg) 1 (fun t ht => ?_) hg
  have hQ : (2 : ℝ) ≤ (q t : ℝ) := by exact_mod_cast (hq_prime t).two_le
  exact search_le t ht (q t) _ _ hQ (hbound t)
