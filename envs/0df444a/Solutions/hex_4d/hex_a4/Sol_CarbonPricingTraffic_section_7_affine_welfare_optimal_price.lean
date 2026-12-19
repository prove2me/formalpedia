-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_welfare_optimal_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:57:10.743877+00:00
-- url     : https://prove2.me/submissions/98ae90a4-0ad0-4034-93c2-69d13a4ead8c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_7f.hex_99.Thm_CarbonPricingTraffic_section_7_affine_curve_constant_tail
import Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz

namespace CarbonPricingTraffic.REV

lemma G1_affine (N : Inst) (g0 : N.Path → ℝ) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : ∃ c d : ℝ, ∀ s ∈ I, N.G1 g0 (x s) = c + s * d := by
  obtain ⟨α, β, hαβ⟩ := h
  refine ⟨∑ p, g0 p * α p, ∑ p, g0 p * β p, fun s hs => ?_⟩
  rw [hαβ s hs]
  simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- An interior maximum of `c s + d s²` on an open interval is a critical point with `d ≤ 0`. -/
lemma interior_max (c d a b l : ℝ) (ha : a < l) (hb : l < b)
    (hmax : ∀ s, a < s → s < b → c * s + d * s ^ 2 ≤ c * l + d * l ^ 2) :
    c + 2 * d * l = 0 ∧ d ≤ 0 := by
  set η := min (l - a) (b - l) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηa : η ≤ l - a := min_le_left _ _
  have hηb : η ≤ b - l := min_le_right _ _
  have key : ∀ h : ℝ, |h| < η → h * (c + 2 * d * l) + d * h ^ 2 ≤ 0 := by
    intro h hh
    have h1 := (abs_lt.mp hh).1
    have h2 := (abs_lt.mp hh).2
    have := hmax (l + h) (by linarith) (by linarith)
    nlinarith
  set D := c + 2 * d * l with hD
  have hD : D = 0 := by
    by_contra hne
    set K := |d| + 1 with hK
    have hK0 : 0 < K := by positivity
    have hdK : |d| ≤ K := by linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · set h := -min (η / 2) (-D / (2 * K)) with hh
      have hm0 : 0 < min (η / 2) (-D / (2 * K)) := lt_min (by linarith) (by
        apply div_pos (by linarith) (by linarith))
      have hm1 : min (η / 2) (-D / (2 * K)) ≤ η / 2 := min_le_left _ _
      have hm2 : min (η / 2) (-D / (2 * K)) ≤ -D / (2 * K) := min_le_right _ _
      have habs : |h| < η := by
        rw [hh, abs_neg, abs_of_pos hm0]; linarith
      have := key h habs
      set m := min (η / 2) (-D / (2 * K))
      have hm2' : m * (2 * K) ≤ -D := by rwa [le_div_iff₀ (by linarith)] at hm2
      have hdm : -(|d| * m ^ 2) ≤ d * m ^ 2 := by
        have := neg_abs_le d
        nlinarith [sq_nonneg m]
      have hdm2 : |d| * m ^ 2 ≤ K * m ^ 2 := mul_le_mul_of_nonneg_right hdK (sq_nonneg m)
      have hmm : m * (m * (2 * K)) ≤ m * (-D) := mul_le_mul_of_nonneg_left hm2' hm0.le
      have hKm : 0 < K * m ^ 2 := by positivity
      rw [hh] at this
      nlinarith
    · set m := min (η / 2) (D / (2 * K)) with hmdef
      have hm0 : 0 < m := lt_min (by linarith) (by apply div_pos hpos (by linarith))
      have hm1 : m ≤ η / 2 := min_le_left _ _
      have hm2 : m ≤ D / (2 * K) := min_le_right _ _
      have habs : |m| < η := by rw [abs_of_pos hm0]; linarith
      have := key m habs
      have hm2' : m * (2 * K) ≤ D := by rwa [le_div_iff₀ (by linarith)] at hm2
      have hdm : -(|d| * m ^ 2) ≤ d * m ^ 2 := by
        have := neg_abs_le d
        nlinarith [sq_nonneg m]
      have hdm2 : |d| * m ^ 2 ≤ K * m ^ 2 := mul_le_mul_of_nonneg_right hdK (sq_nonneg m)
      have hmm : m * (m * (2 * K)) ≤ m * D := mul_le_mul_of_nonneg_left hm2' hm0.le
      have hKm : 0 < K * m ^ 2 := by positivity
      nlinarith
  refine ⟨hD, ?_⟩
  have := key (η / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [hD, mul_zero, zero_add] at this
  by_contra hd
  push Not at hd
  have : 0 < d * (η / 2) ^ 2 := mul_pos hd (by positivity)
  linarith

lemma travel_quadratic (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₂ ∧ ∀ s ∈ I,
      ∑ p, (∑ q, A p q * x s q + b p) * x s p = a₀ + a₁ * s + a₂ * s ^ 2 := by
  obtain ⟨α, β, hαβ⟩ := h
  set u : N.Path → ℝ := fun p => ∑ q, A p q * α q + b p
  set v : N.Path → ℝ := fun p => ∑ q, A p q * β q
  refine ⟨∑ p, u p * α p, ∑ p, (u p * β p + v p * α p), ∑ p, β p * v p, ?_, fun s hs => ?_⟩
  · by_cases hβ : β = 0
    · simp [hβ]
    · exact (hA β hβ).le
  rw [hαβ s hs]
  have e : ∀ p, ∑ q, A p q * (α + s • β) q + b p = u p + s * v p := by
    intro p
    simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_right_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [Finset.sum_congr rfl (fun p _ => by rw [e p])]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

end CarbonPricingTraffic.REV

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) (κ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let W : ℝ → ℝ := fun l => ∑ p, τ (xf l) p * xf l p + κ * N.G1 g0 (xf l)
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        ∃ lW : ℝ, 0 ≤ lW ∧ lW ≤ t (Fin.last n) ∧ (∀ l, 0 ≤ l → W lW ≤ W l) ∧
          ((∃ k : Fin (n + 1), lW = t k) ∨
            ∃ k : Fin n, t k.castSucc < lW ∧ lW < t k.succ ∧ ∃ w₀ w₁ w₂ : ℝ, 0 < w₂ ∧
              (∀ s ∈ Set.Icc (t k.castSucc) (t k.succ), W s = w₀ + w₁ * s + w₂ * s ^ 2) ∧
              lW = -w₁ / (2 * w₂)) := by
  intro τ
  obtain ⟨xf, hu, n, hn, t, ht0, htm, hpc, htail, -, -⟩ :=
    section_7_affine_curve_constant_tail N A b g0 hA
  obtain ⟨-, -, -, xf', hxc', hu'⟩ := section_7_affine_curve_lipschitz N A b g0 hA
  have hxx : xf' = xf := by
    funext l
    exact (hu l (xf' l)).mp ((hu' l (xf' l)).mpr rfl)
  have hxc : Continuous xf := hxx ▸ hxc'
  refine ⟨xf, hu, ?_⟩
  intro W
  set a := t (Fin.last n) with ha
  have ha0 : 0 ≤ a := by rw [ha, ← ht0]; exact htm.monotone (Fin.zero_le _)
  have hWc : Continuous W := by
    have hx : ∀ q, Continuous (fun l => xf l q) := fun q => (continuous_apply q).comp hxc
    have hG : Continuous (fun x : N.Flow => N.G1 g0 x) := by
      unfold Inst.G1
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)
    refine Continuous.add (continuous_finsetSum _ fun p _ => Continuous.mul ?_ (hx p))
      (continuous_const.mul (hG.comp hxc))
    show Continuous (fun l => ∑ q, A p q * xf l q + b p)
    exact (continuous_finsetSum _ fun q _ => continuous_const.mul (hx q)).add continuous_const
  have hWtail : ∀ l, a ≤ l → W l = W a := by
    intro l hl
    show ∑ p, τ (xf l) p * xf l p + κ * N.G1 g0 (xf l) = ∑ p, τ (xf a) p * xf a p + κ * N.G1 g0 (xf a)
    rw [htail l hl]
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ha0)
    hWc.continuousOn
  have hglob : ∀ l, 0 ≤ l → W m ≤ W l := by
    intro l hl
    by_cases hla : l ≤ a
    · exact hmin ⟨hl, hla⟩
    · push Not at hla
      rw [hWtail l hla.le]
      exact hmin (show a ∈ Set.Icc 0 a from ⟨ha0, le_rfl⟩)
  have hpiece : ∀ k : Fin n, ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₂ ∧
      ∀ s ∈ Set.Icc (t k.castSucc) (t k.succ), W s = w₀ + w₁ * s + w₂ * s ^ 2 := by
    intro k
    obtain ⟨a₀, a₁, a₂, h2, hq⟩ := REV.travel_quadratic N A b hA xf _ (hpc k)
    obtain ⟨c, d, hcd⟩ := REV.G1_affine N g0 xf _ (hpc k)
    refine ⟨a₀ + κ * c, a₁ + κ * d, a₂, h2, fun s hs => ?_⟩
    show ∑ p, (∑ q, A p q * xf s q + b p) * xf s p + κ * N.G1 g0 (xf s) = _
    rw [hq s hs, hcd s hs]; ring
  refine ⟨n, hn, t, ht0, htm, hpc, htail, ?_⟩
  by_cases hrange : ∃ k : Fin (n + 1), m = t k
  · exact ⟨m, hm.1, hm.2, hglob, Or.inl hrange⟩
  push Not at hrange
  have hm0 : 0 < m := lt_of_le_of_ne hm.1 (fun h => hrange 0 (by rw [← h, ht0]))
  have hma : m < a := lt_of_le_of_ne hm.2 (fun h => hrange (Fin.last n) h)
  classical
  set J := Finset.univ.filter (fun j : Fin (n + 1) => t j < m) with hJ
  have hJne : J.Nonempty := ⟨0, by simp [hJ, ht0, hm0]⟩
  set j := J.max' hJne with hj
  have hjJ : t j < m := by
    have := J.max'_mem hJne
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hjmax : ∀ i, t i < m → i ≤ j := fun i hi => J.le_max' i (by simp [hJ, hi])
  have hjl : j ≠ Fin.last n := fun h => by rw [h] at hjJ; linarith
  have hjlt : j.val < n := by
    have := j.isLt
    have : j.val ≠ n := fun h => hjl (Fin.ext (by simp [h]))
    omega
  set k : Fin n := ⟨j.val, hjlt⟩ with hk
  have hkc : k.castSucc = j := Fin.ext rfl
  have hb : m < t k.succ := by
    rcases lt_or_ge m (t k.succ) with h | h
    · exact h
    · exfalso
      rcases eq_or_lt_of_le h with h' | h'
      · exact hrange k.succ h'.symm
      · have := hjmax k.succ h'
        rw [Fin.le_def] at this
        simp [hk] at this
  obtain ⟨w₀, w₁, w₂, hw2, hW⟩ := hpiece k
  rw [hkc] at hW
  have hj0 : 0 ≤ t j := by rw [← ht0]; exact htm.monotone (Fin.zero_le _)
  have hcrit := REV.interior_max (-w₁) (-w₂) (t j) (t k.succ) m hjJ hb (fun s h1 h2 => by
    have e1 := hW s ⟨h1.le, h2.le⟩
    have e2 := hW m ⟨hjJ.le, hb.le⟩
    have := hglob s (by linarith)
    rw [e1, e2] at this
    linarith)
  have hw2' : w₂ = 0 ∨ 0 < w₂ := by rcases eq_or_lt_of_le hw2 with h | h; exact Or.inl h.symm; exact Or.inr h
  rcases hw2' with hz | hpos
  · have hc : w₁ = 0 := by have := hcrit.1; rw [hz] at this; linarith
    have hWj : W (t j) = W m := by
      rw [hW (t j) ⟨le_rfl, (hjJ.trans hb).le⟩, hW m ⟨hjJ.le, hb.le⟩, hc, hz]; ring
    refine ⟨t j, hj0, htm.monotone (Fin.le_last j), fun l hl => ?_, Or.inl ⟨j, rfl⟩⟩
    rw [hWj]; exact hglob l hl
  · refine ⟨m, hm.1, hm.2, hglob, Or.inr ⟨k, ?_, hb, w₀, w₁, w₂, hpos, ?_, ?_⟩⟩
    · rw [hkc]; exact hjJ
    · rw [hkc]; exact hW
    · have hd2 : 2 * w₂ ≠ 0 := by linarith
      rw [eq_div_iff hd2]; linarith [hcrit.1]
