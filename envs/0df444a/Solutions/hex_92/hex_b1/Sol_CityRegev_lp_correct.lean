-- Prove2me | solution 1 for CityRegev.lp_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:49.301411+00:00
-- url     : https://prove2.me/submissions/28466994-675a-4eed-9856-53032ac9ae7a

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegevSol

open CityRegev Matrix

variable {q : ℕ} [NeZero q]

lemma absZ_le_of_cast (v : ZMod q) (y : ℤ) (h : (y : ZMod q) = v) : absZ v ≤ y.natAbs := by
  unfold absZ
  exact ZMod.natAbs_min_of_le_div_two q _ _ (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le v)

lemma absZ_add_le (a b : ZMod q) : absZ (a + b) ≤ absZ a + absZ b := by
  refine (absZ_le_of_cast (a + b) (a.valMinAbs + b.valMinAbs) (by simp)).trans ?_
  exact Int.natAbs_add_le _ _

lemma absZ_neg_le (a : ZMod q) : absZ (-a) ≤ absZ a := by
  refine (absZ_le_of_cast (-a) (-a.valMinAbs) (by simp)).trans ?_
  simp [absZ]

lemma absZ_sub_le (a b : ZMod q) : absZ (a - b) ≤ absZ a + absZ b := by
  rw [sub_eq_add_neg]
  exact (absZ_add_le a (-b)).trans (Nat.add_le_add_left (absZ_neg_le b) _)

lemma absZ_mul_le (a b : ZMod q) : absZ (a * b) ≤ absZ a * absZ b := by
  refine (absZ_le_of_cast (a * b) (a.valMinAbs * b.valMinAbs) (by simp)).trans ?_
  simp [absZ, Int.natAbs_mul]

omit [NeZero q] in
lemma absZ_zero : absZ (0 : ZMod q) = 0 := by simp [absZ]

lemma absZ_half : absZ (half q) = q / 2 := by
  unfold absZ half
  rw [ZMod.valMinAbs_natCast_of_le_half (le_refl _)]
  exact Int.natAbs_natCast _

lemma absZ_sum_le {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    absZ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, absZ (f i) :=
  Finset.le_sum_of_subadditive absZ absZ_zero.le absZ_add_le s f

lemma absZ_dot_le {k : ℕ} (u v : Fin k → ZMod q) (a b : ℕ) (hu : ∀ i, absZ (u i) ≤ a)
    (hv : ∀ i, absZ (v i) ≤ b) : absZ (u ⬝ᵥ v) ≤ k * (a * b) := by
  unfold dotProduct
  refine (absZ_sum_le _ _).trans ?_
  calc ∑ i : Fin k, absZ (u i * v i) ≤ ∑ _i : Fin k, a * b :=
        Finset.sum_le_sum (fun i _ => (absZ_mul_le _ _).trans (Nat.mul_le_mul (hu i) (hv i)))
    _ = k * (a * b) := by simp

lemma absZ_bvec_le {k : ℕ} (r : Fin k → Bool) (i : Fin k) : absZ (bvec (q := q) r i) ≤ 1 := by
  unfold bvec
  split_ifs
  · exact absZ_le_of_cast 1 1 (by simp)
  · simp [absZ_zero]

theorem decode_correct' (e : ZMod q) (μ : Bool)
    (he : 2 * absZ e < q / 2) : decode (e + encBit q μ) = μ := by
  cases μ
  · have h1 : absZ (half q) ≤ absZ e + absZ (e - half q) := by
      have : half q = e - (e - half q) := by ring
      calc absZ (half q) = absZ (e - (e - half q)) := by rw [← this]
        _ ≤ _ := absZ_sub_le _ _
    rw [absZ_half] at h1
    simp only [encBit, Bool.false_eq_true, if_false, add_zero, decode, decide_eq_false_iff_not,
      not_lt]
    omega
  · have h1 : absZ (half q) ≤ absZ (e + half q) + absZ e := by
      have : half q = (e + half q) - e := by ring
      calc absZ (half q) = absZ ((e + half q) - e) := by rw [← this]
        _ ≤ _ := absZ_sub_le _ _
    rw [absZ_half] at h1
    simp only [encBit, if_true, decode, add_sub_cancel_right, decide_eq_true_eq]
    omega

theorem dual_correct' (n m B : ℕ) (χ : Samp q) (hχ : χ.Bdd B)
    (hB : 2 * ((m + 1) * B) < q / 2) : (dualRegev n m χ).Correct := by
  rintro ⟨M, e⟩ ⟨s, x, x'⟩ μ
  show decode ((bvec e ᵥ* M) ⬝ᵥ s + χ.samp x' + encBit q μ
      - (M *ᵥ s + χ.vec x) ⬝ᵥ bvec e) = μ
  have hid : (bvec e ᵥ* M) ⬝ᵥ s + χ.samp x' + encBit q μ - (M *ᵥ s + χ.vec x) ⬝ᵥ bvec e
      = (χ.samp x' - χ.vec x ⬝ᵥ bvec e) + encBit q μ := by
    rw [← dotProduct_mulVec, add_dotProduct, dotProduct_comm (M *ᵥ s) (bvec e)]
    ring
  rw [hid]
  apply decode_correct'
  have h1 : absZ (χ.vec x ⬝ᵥ bvec (q := q) e) ≤ m * (B * 1) :=
    absZ_dot_le _ _ B 1 (fun i => hχ _) (absZ_bvec_le e)
  have h2 := absZ_sub_le (χ.samp x') (χ.vec x ⬝ᵥ bvec (q := q) e)
  have h3 : absZ (χ.samp x') ≤ B := hχ _
  have : absZ (χ.samp x' - χ.vec x ⬝ᵥ bvec (q := q) e) ≤ (m + 1) * B := by
    calc _ ≤ B + m * (B * 1) := by omega
      _ = (m + 1) * B := by ring
  omega

theorem lp_correct' (n m Bk Be : ℕ) (χk χe : Samp q)
    (hk : χk.Bdd Bk) (he : χe.Bdd Be) (hB : 2 * (Be * ((m + n) * Bk + 1)) < q / 2) :
    (lp n m χk χe).Correct := by
  rintro ⟨M, s, e⟩ ⟨r, e₁, e₂⟩ μ
  show decode (χe.vec r ⬝ᵥ (M *ᵥ χk.vec s + χk.vec e) + χe.samp e₂ + encBit q μ
      - (χe.vec r ᵥ* M + χe.vec e₁) ⬝ᵥ χk.vec s) = μ
  have hid : χe.vec r ⬝ᵥ (M *ᵥ χk.vec s + χk.vec e) + χe.samp e₂ + encBit q μ
      - (χe.vec r ᵥ* M + χe.vec e₁) ⬝ᵥ χk.vec s
      = (χe.vec r ⬝ᵥ χk.vec e + χe.samp e₂ - χe.vec e₁ ⬝ᵥ χk.vec s) + encBit q μ := by
    rw [dotProduct_add, add_dotProduct, dotProduct_mulVec]
    ring
  rw [hid]
  apply decode_correct'
  have h1 : absZ (χe.vec r ⬝ᵥ χk.vec e) ≤ m * (Be * Bk) :=
    absZ_dot_le _ _ Be Bk (fun i => he _) (fun i => hk _)
  have h2 : absZ (χe.vec e₁ ⬝ᵥ χk.vec s) ≤ n * (Be * Bk) :=
    absZ_dot_le _ _ Be Bk (fun i => he _) (fun i => hk _)
  have h3 : absZ (χe.samp e₂) ≤ Be := he _
  have h4 := absZ_sub_le (χe.vec r ⬝ᵥ χk.vec e + χe.samp e₂) (χe.vec e₁ ⬝ᵥ χk.vec s)
  have h5 := absZ_add_le (χe.vec r ⬝ᵥ χk.vec e) (χe.samp e₂)
  have : absZ (χe.vec r ⬝ᵥ χk.vec e + χe.samp e₂ - χe.vec e₁ ⬝ᵥ χk.vec s)
      ≤ Be * ((m + n) * Bk + 1) := by
    calc _ ≤ m * (Be * Bk) + Be + n * (Be * Bk) := by omega
      _ = Be * ((m + n) * Bk + 1) := by ring
  omega

end CityRegevSol

open CityRegev Matrix in
theorem solution {q : ℕ} [NeZero q] (n m Bk Be : ℕ) (χk χe : Samp q)
    (hk : χk.Bdd Bk) (he : χe.Bdd Be) (hB : 2 * (Be * ((m + n) * Bk + 1)) < q / 2) :
    (lp n m χk χe).Correct :=
  CityRegevSol.lp_correct' n m Bk Be χk χe hk he hB
