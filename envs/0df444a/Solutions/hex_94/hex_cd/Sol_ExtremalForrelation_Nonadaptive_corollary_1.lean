-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:53:56.650713+00:00
-- url     : https://prove2.me/submissions/7e1ff3b8-2221-41f9-8a2f-0758fd88ce1a

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_7d.hex_68.Thm_ExtremalForrelation_Nonadaptive_lemma_2
import Theorems.hex_1e.hex_03.Thm_ExtremalForrelation_Nonadaptive_lemma_5
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical
namespace ExtremalForrelation.Nonadaptive.Cor1Aux
open ExtremalForrelation.Nonadaptive

lemma minBin_mem {n : ℕ} (s : Finset (V n)) (hs : s.Nonempty) : minBin s ∈ s := by
  unfold minBin; rw [dif_pos hs]; exact (s.exists_min_image binVal hs).choose_spec.1

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have h := minBin_mem (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp⟩
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_comm {n : ℕ} (a b : V n) : dot a b = dot b a := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma dot_zero_left {n : ℕ} (a : V n) : dot 0 a = 0 := by simp [dot]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma add_self' {n : ℕ} (a : V n) : a + a = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a k = x; fin_cases x <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  rcases Nat.even_or_odd (a.val + b.val) with h | h
  · rw [h.neg_one_pow, (Nat.even_iff.mp h ▸ (by norm_num : Even 0) : Even ((a.val + b.val) % 2)).neg_one_pow]
  · rw [h.neg_one_pow, (Nat.odd_iff.mp h ▸ (by norm_num : Odd 1) : Odd ((a.val + b.val) % 2)).neg_one_pow]

lemma neg_one_pow_sq (a : ZMod 2) : (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ a.val = 1 := by
  rw [← neg_one_pow_add, zmod2_add_self]; simp

lemma mk_eq_iff_add_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (x y : V n) :
    (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk y ↔ x + y ∈ W := by
  rw [Submodule.Quotient.eq, sub_eq_add']

lemma two_rpow_neg_half {n : ℕ} (hn : 2 ∣ n) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k) / 2 = k by omega, show (-((2 * k : ℕ) : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma chi_sq {n : ℕ} (f : V n → ZMod 2) (x : V n) : chi f x * chi f x = 1 := by
  unfold chi; exact neg_one_pow_sq (f x)

lemma abs_chi {n : ℕ} (f : V n → ZMod 2) (x : V n) : |chi f x| = 1 := by
  unfold chi; rw [abs_pow, abs_neg, abs_one, one_pow]

/-- The dual of Lemma 5: `ĝ(x) = 2^{-n/2} (-1)^s χ_f(x)`. -/
lemma lemma_5_dual {n : ℕ} (hn : 4 ∣ n) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (π : (V n ⧸ K) ≃ (V n ⧸ orth K))
    (h : V n ⧸ K → ZMod 2) (s : ZMod 2) (x : V n) :
    ExtremalForrelation.Nonadaptive.fourier (chi (gFun K π (hbarOf K π h s))) x =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * (-1 : ℝ) ^ s.val * chi (fFun K π h) x := by
  set D0 : V n ⧸ orth K := π (Submodule.Quotient.mk x) with hD0
  have horth := (orth_basics K).2.1
  unfold ExtremalForrelation.Nonadaptive.fourier
  rw [← Finset.sum_fiberwise Finset.univ (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ orth K))]
  have hfib : ∀ D : V n ⧸ orth K,
      ∑ y ∈ Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ orth K) = D),
        chi (gFun K π (hbarOf K π h s)) y * (-1 : ℝ) ^ (dot y x).val =
      (-1 : ℝ) ^ (hbarOf K π h s D).val * (if D = D0 then
        (-1 : ℝ) ^ (dot (rep (orth K) D) (rep K (π.symm D) + x)).val *
          (Nat.card (orth K) : ℝ) else 0) := by
    intro D
    have e1 : ∀ y ∈ Finset.univ.filter
        (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ orth K) = D),
        chi (gFun K π (hbarOf K π h s)) y * (-1 : ℝ) ^ (dot y x).val =
        (-1 : ℝ) ^ (hbarOf K π h s D).val * (-1 : ℝ) ^ (dot y (rep K (π.symm D) + x)).val := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      unfold chi gFun
      rw [hy, dot_add_right, neg_one_pow_add, neg_one_pow_add, dot_comm (rep K (π.symm D)) y]; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    congr 1
    have l2 := lemma_2 hn (orth K) (rep (orth K) D) (rep K (π.symm D) + x)
    rw [rep_mk, horth] at l2
    rw [l2]
    have hiff : rep K (π.symm D) + x ∈ K ↔ D = D0 := by
      rw [← mk_eq_iff_add_mem, rep_mk, hD0, Equiv.symm_apply_eq]
    by_cases hc : D = D0
    · rw [if_pos (hiff.2 hc), if_pos hc]
    · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]
  rw [Finset.sum_congr rfl (fun D _ => hfib D)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hcard : (Nat.card (orth K) : ℝ) = (2 : ℝ) ^ (n / 2) := by
    rw [(orth_basics (orth K)).2.2.1, (orth_basics K).1, hK]; push_cast
    congr 1; omega
  rw [hcard, two_rpow_neg_half (dvd_trans (by norm_num) hn)]
  have hπ : π.symm D0 = Submodule.Quotient.mk x := by rw [hD0, Equiv.symm_apply_apply]
  unfold chi fFun hbarOf
  rw [hπ, ← hD0]
  set φ := rep K (Submodule.Quotient.mk x : V n ⧸ K)
  set ψ := rep (orth K) D0
  rw [dot_add_right, neg_one_pow_add, neg_one_pow_add, neg_one_pow_add, neg_one_pow_add,
    dot_comm φ ψ, dot_comm x ψ]
  have h2n : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ := by
    have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hψψ := neg_one_pow_sq (dot ψ φ)
  calc ((2 : ℝ) ^ n)⁻¹ * ((-1 : ℝ) ^ (h (Submodule.Quotient.mk x)).val * (-1 : ℝ) ^ (dot ψ φ).val *
        (-1 : ℝ) ^ s.val * ((-1 : ℝ) ^ (dot ψ φ).val * (-1 : ℝ) ^ (dot ψ x).val *
          (2 : ℝ) ^ (n / 2)))
      = (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n / 2)) * ((-1 : ℝ) ^ (dot ψ φ).val *
          (-1 : ℝ) ^ (dot ψ φ).val) * ((-1 : ℝ) ^ s.val *
        ((-1 : ℝ) ^ (dot ψ x).val * (-1 : ℝ) ^ (h (Submodule.Quotient.mk x)).val)) := by ring
    _ = _ := by rw [h2n, hψψ]; ring

end ExtremalForrelation.Nonadaptive.Cor1Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Cor1Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (π : (V n ⧸ K) ≃ (V n ⧸ orth K))
    (h : V n ⧸ K → ZMod 2) (s : ZMod 2) :
    IsBent (chi (fFun K π h)) ∧ IsBent (chi (gFun K π (hbarOf K π h s))) ∧
      forr (chi (fFun K π h)) (chi (gFun K π (hbarOf K π h s))) = (-1 : ℝ) ^ s.val := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
  have habs : ∀ a : ZMod 2, |(-1 : ℝ) ^ a.val| = 1 := fun a => by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  refine ⟨fun y => ?_, fun x => ?_, ?_⟩
  · rw [lemma_5 hn K hK π h s y, abs_mul, abs_mul, habs, abs_chi, abs_of_pos hpos]; ring
  · rw [lemma_5_dual hn K hK π h s x, abs_mul, abs_mul, habs, abs_chi, abs_of_pos hpos]; ring
  · unfold forr
    simp_rw [lemma_5 hn K hK π h s]
    have : ∀ x : V n, (2 : ℝ) ^ (-(n : ℝ) / 2) * (-1 : ℝ) ^ s.val *
        chi (gFun K π (hbarOf K π h s)) x * chi (gFun K π (hbarOf K π h s)) x =
        (2 : ℝ) ^ (-(n : ℝ) / 2) * (-1 : ℝ) ^ s.val := by
      intro x; rw [mul_assoc _ (chi _ x), chi_sq, mul_one]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_const, Finset.card_univ,
      two_rpow_neg_half (dvd_trans (by norm_num) hn)]
    have hc : (Fintype.card (V n) : ℝ) = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast
      rw [← pow_add]; congr 1; omega
    rw [nsmul_eq_mul, hc]; field_simp
