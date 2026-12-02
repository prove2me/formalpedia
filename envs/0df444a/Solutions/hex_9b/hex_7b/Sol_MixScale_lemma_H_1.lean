-- Prove2me | solution 1 for MixScale.lemma_H_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:12:29.986023+00:00
-- url     : https://prove2.me/submissions/3bf38ed7-c8d8-44b0-94c5-2ed854bf05bf

import Mathlib
import Definitions.hex_1f.hex_de.Def_MixScale_Model
import Definitions.hex_76.hex_69.Def_MixScale_Scalar

section
namespace MixScale.Dev.H1

/-- Lipschitz bound for `x ↦ x^(-p)` on `[lo, ∞)`. -/
lemma rpow_neg_lip (p lo : ℝ) (hp : 0 < p) (hlo : 0 < lo) (x y : ℝ) (hx : lo ≤ x) (hy : lo ≤ y) :
    |x ^ (-p) - y ^ (-p)| ≤ p * lo ^ (-p - 1) * |x - y| := by
  have hd : ∀ z ∈ Set.Ici lo, HasDerivWithinAt (fun z : ℝ => z ^ (-p)) ((-p) * z ^ (-p - 1))
      (Set.Ici lo) z := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hlo hz
    exact (Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).hasDerivWithinAt
  have hb : ∀ z ∈ Set.Ici lo, ‖(-p) * z ^ (-p - 1)‖ ≤ p * lo ^ (-p - 1) := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hlo hz
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hz0 _)]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    exact Real.rpow_le_rpow_of_nonpos hlo hz (by linarith : -p - 1 ≤ 0)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici lo) hy hx
  simpa [Real.norm_eq_abs] using this


end MixScale.Dev.H1

namespace MixScale
open Dev.H1

theorem chk_lemma_H_1 (S : ProfileSpec) (hS : IsEffectiveProfile S) (k : ℕ) (M K Δ wstar : ℝ)
    (b v w : Fin k → ℝ) (hsc : Scalar17 M K Δ wstar b v w) (hw : ∀ j, w j = 1 / (k : ℝ))
    (R : ℝ) (hR : 0 < R) (t : ℝ) (ahat ζhat βhat : Fin k → ℝ)
    (ht : Real.sqrt (∑ j, ((ahat j - ampl S (w j) (v j)) ^ 2 +
      (ζhat j - corr S (w j) (v j) / R ^ S.α) ^ 2 + (βhat j - R * b j) ^ 2)) ≤ t) (j : Fin k) :
    |βhat j / R - b j| ≤ t / R ∧
    |(S.c0 / ((k : ℝ) * clip (S.c0 / k * K ^ (-S.q / 2)) (S.c0 / k * K ^ (S.q / 2)) (ahat j))) ^
        (2 / S.q) - v j| ≤ (2 * k / (S.q * S.c0)) * K ^ (1 + S.q / 2) * t := by
  obtain ⟨hq, -, hc0, -⟩ := hS
  obtain ⟨hM, hK, -, -, -, -, hv, -, -⟩ := hsc
  have hk : (0 : ℝ) < k := by exact_mod_cast Fin.pos j
  have hK0 : 0 < K := by linarith
  have hZ : ∀ i, (ahat i - ampl S (w i) (v i)) ^ 2 + (ζhat i - corr S (w i) (v i) / R ^ S.α) ^ 2 +
      (βhat i - R * b i) ^ 2 ≤ ∑ j, ((ahat j - ampl S (w j) (v j)) ^ 2 +
      (ζhat j - corr S (w j) (v j) / R ^ S.α) ^ 2 + (βhat j - R * b j) ^ 2) := fun i =>
    Finset.single_le_sum (f := fun j => (ahat j - ampl S (w j) (v j)) ^ 2 +
      (ζhat j - corr S (w j) (v j) / R ^ S.α) ^ 2 + (βhat j - R * b j) ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i)
  have hbt : |βhat j - R * b j| ≤ t := by
    refine le_trans (Real.abs_le_sqrt ?_) ht
    refine le_trans ?_ (hZ j)
    nlinarith [sq_nonneg (ahat j - ampl S (w j) (v j)),
      sq_nonneg (ζhat j - corr S (w j) (v j) / R ^ S.α)]
  have hat : |ahat j - ampl S (w j) (v j)| ≤ t := by
    refine le_trans (Real.abs_le_sqrt ?_) ht
    refine le_trans ?_ (hZ j)
    nlinarith [sq_nonneg (βhat j - R * b j),
      sq_nonneg (ζhat j - corr S (w j) (v j) / R ^ S.α)]
  refine ⟨?_, ?_⟩
  · have : βhat j / R - b j = (βhat j - R * b j) / R := by field_simp
    rw [this, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right hbt hR.le
  · set A0 : ℝ := S.c0 / k with hA0
    have hA0pos : 0 < A0 := by positivity
    set p : ℝ := 2 / S.q with hp
    have hp0 : 0 < p := by positivity
    set lo : ℝ := A0 * K ^ (-S.q / 2) with hlo
    set hi : ℝ := A0 * K ^ (S.q / 2) with hhi
    have hlo0 : 0 < lo := by positivity
    obtain ⟨hv1, hv2⟩ := hv j
    have hvpos : 0 < v j := lt_of_lt_of_le (inv_pos.2 hK0) hv1
    set aj := ampl S (w j) (v j) with haj
    have hajeq : aj = A0 * v j ^ (-S.q / 2) := by
      simp only [haj, ampl, hw j, hA0]; field_simp
    -- aj in [lo, hi]
    have hajlo : lo ≤ aj := by
      rw [hajeq]; refine mul_le_mul_of_nonneg_left ?_ hA0pos.le
      exact Real.rpow_le_rpow_of_nonpos hvpos hv2 (by linarith [hq] : -S.q / 2 ≤ 0)
    have hajhi : aj ≤ hi := by
      rw [hajeq]; refine mul_le_mul_of_nonneg_left ?_ hA0pos.le
      have : v j ^ (-S.q / 2) ≤ (K⁻¹) ^ (-S.q / 2) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.2 hK0) hv1 (by linarith [hq] : -S.q / 2 ≤ 0)
      rw [Real.inv_rpow hK0.le, ← Real.rpow_neg hK0.le] at this
      have e : -(-S.q / 2) = S.q / 2 := by ring
      rwa [e] at this
    have hlohi : lo ≤ hi := hajlo.trans hajhi
    set x := clip lo hi (ahat j) with hx
    have hxlo : lo ≤ x := le_max_left _ _
    have hclip_aj : clip lo hi aj = aj := by
      simp only [clip]; rw [min_eq_right hajhi, max_eq_right hajlo]
    have hxa : |x - aj| ≤ t := by
      have : x - aj = clip lo hi (ahat j) - clip lo hi aj := by rw [hclip_aj]
      rw [this]
      refine le_trans ?_ hat
      simp only [clip]
      -- max lo (min hi ·) is 1-Lipschitz
      have h1 : ∀ u u' : ℝ, |min hi u - min hi u'| ≤ |u - u'| := fun u u' => by
        rw [abs_le]
        constructor <;> simp only [min_def] <;> split_ifs <;>
          linarith [le_abs_self (u - u'), neg_abs_le (u - u')]
      have h2 : ∀ u u' : ℝ, |max lo u - max lo u'| ≤ |u - u'| := fun u u' => by
        rw [abs_le]
        constructor <;> simp only [max_def] <;> split_ifs <;>
          linarith [le_abs_self (u - u'), neg_abs_le (u - u')]
      exact (h2 _ _).trans (h1 _ _)
    have hfa : (S.c0 / ((k : ℝ) * aj)) ^ p = v j := by
      have : S.c0 / ((k : ℝ) * aj) = (v j ^ (-S.q / 2))⁻¹ := by
        rw [hajeq, hA0]; field_simp
      rw [this, ← Real.rpow_neg hvpos.le, ← Real.rpow_mul hvpos.le, hp]
      have : -(-S.q / 2) * 0 = 0 := by ring
      have e : (-S.q / 2) * (2 / S.q) = -1 := by field_simp
      rw [show -(-S.q / 2) * (2 / S.q) = 1 by field_simp]
      simp
    -- the function (c0/(k x))^p = A0^p * x^(-p)
    have hfun : ∀ y : ℝ, 0 < y → (S.c0 / ((k : ℝ) * y)) ^ p = A0 ^ p * y ^ (-p) := by
      intro y hy
      have : S.c0 / ((k : ℝ) * y) = A0 / y := by rw [hA0]; field_simp
      rw [this, Real.div_rpow hA0pos.le hy.le, Real.rpow_neg hy.le]; ring
    have hapos : 0 < aj := lt_of_lt_of_le hlo0 hajlo
    have hxpos : 0 < x := lt_of_lt_of_le hlo0 hxlo
    rw [← hfa, hfun x hxpos, hfun aj hapos, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < A0 ^ p)]
    have hL := rpow_neg_lip p lo hp0 hlo0 x aj hxlo hajlo
    have hconst : A0 ^ p * (p * lo ^ (-p - 1)) = (2 * k / (S.q * S.c0)) * K ^ (1 + S.q / 2) := by
      have e1 : lo ^ (-p - 1) = A0 ^ (-p - 1) * K ^ (1 + S.q / 2) := by
        rw [hlo, Real.mul_rpow hA0pos.le (by positivity), ← Real.rpow_mul hK0.le]
        congr 2
        rw [hp]; field_simp; ring
      have e2 : A0 ^ p * A0 ^ (-p - 1) = A0⁻¹ := by
        rw [← Real.rpow_add hA0pos, show p + (-p - 1) = -1 by ring, Real.rpow_neg_one]
      calc A0 ^ p * (p * lo ^ (-p - 1)) = p * (A0 ^ p * A0 ^ (-p - 1)) * K ^ (1 + S.q / 2) := by
            rw [e1]; ring
        _ = _ := by rw [e2, hp, hA0]; field_simp
    calc A0 ^ p * |x ^ (-p) - aj ^ (-p)| ≤ A0 ^ p * (p * lo ^ (-p - 1) * |x - aj|) := by gcongr
      _ ≤ A0 ^ p * (p * lo ^ (-p - 1) * t) := by gcongr
      _ = _ := by
        rw [show A0 ^ p * (p * lo ^ (-p - 1) * t) = (A0 ^ p * (p * lo ^ (-p - 1))) * t by ring, hconst]

end MixScale
end

theorem solution : type_of% @MixScale.chk_lemma_H_1 := @MixScale.chk_lemma_H_1
