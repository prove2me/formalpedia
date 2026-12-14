-- Prove2me | solution 1 for ContractionLemma.lemma_A_13_precision_of_hermite_recovery
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:10:18.42932+00:00
-- url     : https://prove2.me/submissions/c0c4d69e-09c1-42dd-8835-cefff41b5fa7

import Mathlib
import Definitions.hex_cc.hex_ac.Def_ContractionLemma_kernel
import Definitions.hex_91.hex_c3.Def_ContractionLemma_zoom
import Definitions.hex_d3.hex_44.Def_ContractionLemma_Et

set_option autoImplicit false

open ContractionLemma
open Polynomial

namespace P2M_507d6c77

lemma mem_gridS {a : ℕ} {t : ℤ} : t ∈ gridS a ↔ -(2 ^ a : ℤ) ≤ t ∧ t < 2 ^ a := by
  simp [gridS]

lemma mem_easyPts {a : ℕ} {t : ℤ} : t ∈ easyPts a ↔ t ≠ 0 ∧ -(2 ^ a : ℤ) ≤ t ∧ t < 2 ^ a := by
  simp [easyPts, gridS, Finset.mem_erase]

lemma alpha_pos (a : ℕ) : 0 < alpha a := by unfold alpha; positivity

lemma alpha_ne_zero (a : ℕ) : alpha a ≠ 0 := (alpha_pos a).ne'

lemma alpha_eq (a : ℕ) : alpha a = ((2 ^ (a + 1) : ℤ) : ℚ) := by simp [alpha]

lemma v_le_of_abs_lt {d : ℤ} (hd : d ≠ 0) {n : ℕ} (hb : |d| < 2 ^ (n + 1)) :
    padicValInt 2 d ≤ n := by
  by_contra h
  push Not at h
  have h1 : (2 : ℤ) ^ (n + 1) ∣ d :=
    (pow_dvd_pow 2 (Nat.succ_le_of_lt h)).trans (padicValInt_dvd (p := 2) d)
  have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hd
  have h3 : ((2 : ℤ) ^ (n + 1)).natAbs = 2 ^ (n + 1) := by
    rw [Int.natAbs_pow]; rfl
  rw [h3] at h2
  have h4 : (|d| : ℤ) = (d.natAbs : ℤ) := Int.abs_eq_natAbs d
  rw [h4] at hb
  have : ((2 ^ (n + 1) : ℕ) : ℤ) ≤ (d.natAbs : ℤ) := by exact_mod_cast h2
  push_cast at this
  omega

lemma v_easy_le {a : ℕ} {t : ℤ} (ht : t ∈ easyPts a) : padicValInt 2 t ≤ a := by
  rw [mem_easyPts] at ht
  apply v_le_of_abs_lt ht.1
  rw [abs_lt]; constructor <;> push_cast [pow_succ] <;> omega

lemma v_sub_le {a : ℕ} {t t' : ℤ} (ht : t ∈ gridS a) (ht' : t' ∈ gridS a) (hne : t ≠ t') :
    padicValInt 2 (t - t') ≤ a := by
  rw [mem_gridS] at ht ht'
  apply v_le_of_abs_lt (sub_ne_zero.2 hne)
  rw [abs_lt]; constructor <;> push_cast [pow_succ] <;> omega

/-! ### Rationals with odd denominator -/

def O2 : Subring ℚ where
  carrier := {x | ¬ 2 ∣ x.den}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 (h.trans (Rat.mul_den_dvd x y)) with h1 | h1
    exacts [hx h1, hy h1]
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 (h.trans (Rat.add_den_dvd x y)) with h1 | h1
    exacts [hx h1, hy h1]
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa [Rat.neg_den] using hx

lemma mem_O2 {x : ℚ} : x ∈ O2 ↔ ¬ 2 ∣ x.den := Iff.rfl

lemma not_two_dvd_den_iff {x : ℚ} (hx : x ≠ 0) : ¬ 2 ∣ x.den ↔ 0 ≤ padicValRat 2 x := by
  rw [padicValRat_def]
  constructor
  · intro h
    rw [padicValNat.eq_zero_of_not_dvd h]
    simp
  · intro h hd
    have h1 : 1 ≤ padicValNat 2 x.den := one_le_padicValNat_of_dvd x.den_nz hd
    have h2 : ¬ ((2 : ℕ) : ℤ) ∣ x.num := by
      intro h2
      have hc := x.reduced
      have h3 : 2 ∣ x.num.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]; exact (dvd_abs _ _).2 h2
      have := Nat.dvd_gcd h3 hd
      rw [hc] at this
      norm_num at this
    rw [padicValInt.eq_zero_of_not_dvd h2] at h
    omega

lemma mem_O2_of_val {x : ℚ} (h : x = 0 ∨ 0 ≤ padicValRat 2 x) : x ∈ O2 := by
  rcases h with rfl | h
  · exact O2.zero_mem
  · by_cases hx : x = 0
    · rw [hx]; exact O2.zero_mem
    · exact (not_two_dvd_den_iff hx).2 h

lemma val_of_mem_O2 {x : ℚ} (h : x ∈ O2) : x = 0 ∨ 0 ≤ padicValRat 2 x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((not_two_dvd_den_iff hx).1 h)

lemma alpha_div_mem_O2 {a : ℕ} {d : ℤ} (hd : d ≠ 0) (hv : padicValInt 2 d ≤ a) :
    alpha a / (d : ℚ) ∈ O2 := by
  apply mem_O2_of_val
  right
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  rw [padicValRat.div (alpha_ne_zero a) hd', padicValRat.of_int, alpha, padicValRat.pow, h2]
  push_cast
  omega

/-! ### Part (b) -/

lemma zoom_Et (a : ℕ) (q : ℕ → ℕ) (t : ℤ) :
    zoom a t (Et a q t) = ∏ t' ∈ (easyPts a).erase t,
      (1 + C (alpha a / ((t : ℚ) - t')) * X) ^ orderAt q t' := by
  unfold zoom Et
  rw [prod_comp]
  refine Finset.prod_congr rfl fun t' ht' => ?_
  rw [pow_comp, mul_comp, C_comp, sub_comp, X_comp, C_comp]
  congr 1
  have hne : (t : ℚ) - t' ≠ 0 := by
    have : t' ≠ t := (Finset.mem_erase.1 ht').1
    rw [sub_ne_zero]; exact_mod_cast this.symm
  have : C ((t : ℚ) - t')⁻¹ * (C (t : ℚ) + C (alpha a) * X - C (t' : ℚ)) =
      C (((t : ℚ) - t')⁻¹ * ((t : ℚ) - t')) + C (((t : ℚ) - t')⁻¹ * alpha a) * X := by
    simp only [C_mul, C_sub]; ring
  rw [this, inv_mul_cancel₀ hne, C_1, div_eq_inv_mul]

lemma coeff_zoom_Et_mem (a : ℕ) (q : ℕ → ℕ) {t : ℤ} (ht : t ∈ easyPts a) (n : ℕ) :
    (zoom a t (Et a q t)).coeff n ∈ O2 := by
  have hmem : zoom a t (Et a q t) ∈ Polynomial.lifts (O2.subtype : O2 →+* ℚ) := by
    rw [zoom_Et]
    refine Subsemiring.prod_mem _ fun t' ht' => Subsemiring.pow_mem _ ?_ _
    refine Subsemiring.add_mem _ (Subsemiring.one_mem _) (Subsemiring.mul_mem _ ?_ (X_mem_lifts _))
    have hβ : alpha a / ((t : ℚ) - t') ∈ O2 := by
      have h1 : (t : ℚ) - t' = ((t - t' : ℤ) : ℚ) := by push_cast; ring
      rw [h1]
      have hne : t ≠ t' := fun h => (Finset.mem_erase.1 ht').1 h.symm
      exact alpha_div_mem_O2 (sub_ne_zero.2 hne)
        (v_sub_le (Finset.mem_of_mem_erase ht)
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht')) hne)
    have := C_mem_lifts (O2.subtype : O2 →+* ℚ) ⟨_, hβ⟩
    simpa using this
  rw [lifts_iff_coeff_lifts] at hmem
  obtain ⟨c, hc⟩ := hmem n
  rw [← hc]; exact c.2

lemma coeff_zero_zoom_Et (a : ℕ) (q : ℕ → ℕ) (t : ℤ) : (zoom a t (Et a q t)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, zoom_Et, eval_prod]
  apply Finset.prod_eq_one
  intro t' _
  simp

lemma constantCoeff_zoom_Et (a : ℕ) (q : ℕ → ℕ) (t : ℤ) :
    PowerSeries.constantCoeff ((zoom a t (Et a q t) : ℚ[X]) : PowerSeries ℚ) = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_zoom_Et]

lemma coeff_inv_mem_O2 (φ : PowerSeries ℚ) (h0 : PowerSeries.constantCoeff φ = 1)
    (hφ : ∀ n, PowerSeries.coeff n φ ∈ O2) (n : ℕ) : PowerSeries.coeff n φ⁻¹ ∈ O2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv, h0, inv_one]
    split_ifs with hn
    · exact O2.one_mem
    · refine O2.mul_mem (O2.neg_mem O2.one_mem) (O2.sum_mem fun x _ => ?_)
      split_ifs with hx2
      · exact O2.mul_mem (hφ _) (ih _ hx2)
      · exact O2.zero_mem

lemma coeff_invZoomEt_mem (a : ℕ) (q : ℕ → ℕ) {t : ℤ} (ht : t ∈ easyPts a) (k : ℕ) :
    PowerSeries.coeff k (invZoomEt a q t) ∈ O2 :=
  coeff_inv_mem_O2 _ (constantCoeff_zoom_Et a q t)
    (fun n => by rw [Polynomial.coeff_coe]; exact coeff_zoom_Et_mem a q ht n) k

lemma partB (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (ht : t ∈ easyPts a) :
    PowerSeries.constantCoeff (invZoomEt a q t) = 1 ∧
      ∀ k, ¬ 2 ∣ (PowerSeries.coeff k (invZoomEt a q t)).den := by
  refine ⟨?_, fun k => coeff_invZoomEt_mem a q ht k⟩
  unfold invZoomEt
  rw [PowerSeries.constantCoeff_inv, constantCoeff_zoom_Et, inv_one]

/-! ### Part (a): Hermite interpolation -/

noncomputable def unzoom (a : ℕ) (t : ℤ) (p : ℚ[X]) : ℚ[X] :=
  p.comp (C (alpha a)⁻¹ * (X - C (t : ℚ)))

lemma zoom_comp_inv (a : ℕ) (t : ℤ) :
    (C (t : ℚ) + C (alpha a) * X).comp (C (alpha a)⁻¹ * (X - C (t : ℚ))) = X := by
  simp only [add_comp, C_comp, mul_comp, X_comp]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (alpha_ne_zero a), C_1, one_mul]
  ring

lemma X_pow_dvd_zoom (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (F : ℚ[X]) :
    X ^ orderAt q t ∣ zoom a t F - zoom a t (Et a q t) * Rt a q t F := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, sub_eq_zero]
  have h1 : (zoom a t (Et a q t) * Rt a q t F).coeff d =
      PowerSeries.coeff d (((zoom a t (Et a q t) : ℚ[X]) : PowerSeries ℚ) *
        ((Rt a q t F : ℚ[X]) : PowerSeries ℚ)) := by
    rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
  rw [h1, ← PowerSeries.coeff_coe_trunc_of_lt hd]
  unfold Rt
  rw [PowerSeries.trunc_mul_trunc, PowerSeries.coeff_coe_trunc_of_lt hd]
  unfold invZoomEt
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_zoom_Et]; exact one_ne_zero),
    mul_one, Polynomial.coeff_coe]

lemma X_sub_C_pow_dvd (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (F : ℚ[X]) :
    (X - C (t : ℚ)) ^ orderAt q t ∣ F - Et a q t * unzoom a t (Rt a q t F) := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_zoom a q t F
  have : F - Et a q t * unzoom a t (Rt a q t F) =
      unzoom a t (zoom a t F - zoom a t (Et a q t) * Rt a q t F) := by
    unfold unzoom zoom
    rw [sub_comp, mul_comp, comp_assoc, comp_assoc, zoom_comp_inv, comp_X, comp_X]
  rw [this, hQ]
  unfold unzoom
  rw [mul_comp, pow_comp, X_comp, mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma dvd_Et_of_ne (a : ℕ) (q : ℕ → ℕ) {t t' : ℤ} (ht : t ∈ easyPts a) (hne : t ≠ t') :
    (X - C (t : ℚ)) ^ orderAt q t ∣ Et a q t' := by
  unfold Et
  have hmem : t ∈ (easyPts a).erase t' := Finset.mem_erase.2 ⟨hne, ht⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  rw [mul_pow]
  exact dvd_mul_left _ _

lemma natDegree_Et_le (a : ℕ) (q : ℕ → ℕ) (t : ℤ) :
    (Et a q t).natDegree ≤ ∑ t' ∈ (easyPts a).erase t, orderAt q t' := by
  unfold Et
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
  refine natDegree_pow_le.trans ?_
  have : (C ((t : ℚ) - t')⁻¹ * (X - C (t' : ℚ))).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  calc orderAt q t' * _ ≤ orderAt q t' * 1 := Nat.mul_le_mul_left _ this
    _ = _ := mul_one _

lemma Rt_zero_order (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (F : ℚ[X]) (hm : orderAt q t = 0) :
    Rt a q t F = 0 := by
  unfold Rt; rw [hm]; simp [PowerSeries.trunc_apply]

lemma natDegree_Rt_lt (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (F : ℚ[X]) (hm : 0 < orderAt q t) :
    (Rt a q t F).natDegree < orderAt q t := by
  unfold Rt
  obtain ⟨m', hm'⟩ : ∃ m', orderAt q t = m' + 1 := ⟨orderAt q t - 1, by omega⟩
  rw [hm']
  exact PowerSeries.natDegree_trunc_lt _ _

lemma Et_mul_H_mem (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (F : ℚ[X]) (ht : t ∈ easyPts a) :
    Et a q t * unzoom a t (Rt a q t F) ∈ degreeLT ℚ (∑ t' ∈ easyPts a, orderAt q t') := by
  rw [mem_degreeLT]
  rcases Nat.eq_zero_or_pos (orderAt q t) with hm | hm
  · rw [Rt_zero_order a q t F hm]
    have h0 : unzoom a t 0 = 0 := by simp [unzoom]
    rw [h0, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hR : (unzoom a t (Rt a q t F)).natDegree < orderAt q t := by
      unfold unzoom
      refine lt_of_le_of_lt natDegree_comp_le ?_
      have h1 : (C (alpha a)⁻¹ * (X - C (t : ℚ))).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
      calc _ ≤ (Rt a q t F).natDegree * 1 := Nat.mul_le_mul_left _ h1
        _ < orderAt q t := by rw [mul_one]; exact natDegree_Rt_lt a q t F hm
    have hE := natDegree_Et_le a q t
    have hsum : ∑ t' ∈ (easyPts a).erase t, orderAt q t' + orderAt q t =
        ∑ t' ∈ easyPts a, orderAt q t' := Finset.sum_erase_add _ _ ht
    by_cases h0 : Et a q t * unzoom a t (Rt a q t F) = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0]
      have := natDegree_mul_le (p := Et a q t) (q := unzoom a t (Rt a q t F))
      exact_mod_cast (show _ < _ by omega)

lemma hermite (a : ℕ) (q : ℕ → ℕ) (F : ℚ[X])
    (hdeg : F.degree < ((∑ t ∈ easyPts a, orderAt q t : ℕ) : WithBot ℕ)) :
    F = ∑ t ∈ easyPts a, Et a q t * unzoom a t (Rt a q t F) := by
  rw [← sub_eq_zero]
  have hmem : F - ∑ t ∈ easyPts a, Et a q t * unzoom a t (Rt a q t F) ∈
      degreeLT ℚ (∑ t ∈ easyPts a, orderAt q t) :=
    Submodule.sub_mem _ (mem_degreeLT.2 hdeg)
      (Submodule.sum_mem _ fun t ht => Et_mul_H_mem a q t F ht)
  have hdvd : ∏ t ∈ easyPts a, (X - C (t : ℚ)) ^ orderAt q t ∣
      F - ∑ t ∈ easyPts a, Et a q t * unzoom a t (Rt a q t F) := by
    apply Finset.prod_dvd_of_coprime
    · intro t _ t' _ hne
      exact ((pairwise_coprime_X_sub_C (s := fun z : ℤ => (z : ℚ)) Int.cast_injective) hne).pow
    · intro t ht
      rw [← Finset.add_sum_erase _ _ ht]
      rw [show ∀ A B C' : ℚ[X], A - (B + C') = (A - B) - C' from fun A B C' => by ring]
      refine dvd_sub (X_sub_C_pow_dvd a q t F) (Finset.dvd_sum fun t' ht' => ?_)
      exact dvd_mul_of_dvd_left (dvd_Et_of_ne a q ht (Finset.ne_of_mem_erase ht').symm) _
  have hdegQ : (∏ t ∈ easyPts a, (X - C (t : ℚ)) ^ orderAt q t).natDegree =
      ∑ t ∈ easyPts a, orderAt q t := by
    rw [natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C _).pow _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  by_contra hne
  have h1 := natDegree_le_of_dvd hdvd hne
  rw [hdegQ] at h1
  rw [mem_degreeLT, degree_eq_natDegree hne] at hmem
  exact absurd hmem (by exact_mod_cast not_lt.2 h1)

lemma eval_unzoom (a : ℕ) (t : ℤ) (p : ℚ[X]) :
    (unzoom a t p).eval 0 = p.eval (-(t : ℚ) / alpha a) := by
  unfold unzoom
  rw [eval_comp]
  congr 1
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  ring

lemma partA (a : ℕ) (q : ℕ → ℕ) (F : ℚ[X])
    (hdeg : F.degree < ((∑ t ∈ easyPts a, orderAt q t : ℕ) : WithBot ℕ)) :
    F.eval 0 = ∑ t ∈ easyPts a, (Et a q t).eval 0 * (Rt a q t F).eval (-(t : ℚ) / alpha a) := by
  conv_lhs => rw [hermite a q F hdeg]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_unzoom]

/-! ### Part (d): precision -/

def Good (p : ℤ) (x : ℚ) : Prop := x = 0 ∨ p ≤ padicValRat 2 x

lemma good_zero (p : ℤ) : Good p 0 := Or.inl rfl

lemma good_mono {p p' : ℤ} {x : ℚ} (h : p' ≤ p) (hx : Good p x) : Good p' x := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

lemma good_neg {p : ℤ} {x : ℚ} (hx : Good p x) : Good p (-x) := by
  rcases hx with hx | hx
  · left; rw [hx, neg_zero]
  · right; rw [padicValRat.neg]; exact hx

lemma good_add {p : ℤ} {x y : ℚ} (hx : Good p x) (hy : Good p y) : Good p (x + y) := by
  rcases hx with hx | hx
  · rw [hx, zero_add]; exact hy
  rcases hy with hy | hy
  · rw [hy, add_zero]; exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · right
    exact le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy)

lemma good_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {p : ℤ} (h : ∀ i ∈ s, Good p (f i)) :
    Good p (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using good_zero p
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact good_add (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

lemma good_mul {p r : ℤ} {x y : ℚ} (hx : Good p x) (hy : Good r y) : Good (p + r) (x * y) := by
  by_cases hx0 : x = 0
  · left; rw [hx0, zero_mul]
  by_cases hy0 : y = 0
  · left; rw [hy0, mul_zero]
  rcases hx with hx | hx
  · exact absurd hx hx0
  rcases hy with hy | hy
  · exact absurd hy hy0
  right
  rw [padicValRat.mul hx0 hy0]
  omega

lemma good_pow {p : ℤ} {x : ℚ} (hx : Good p x) (n : ℕ) : Good (n * p) (x ^ n) := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rw [pow_succ]
    have := good_mul ih hx
    convert this using 1; push_cast; ring

lemma good_self (x : ℚ) : Good (padicValRat 2 x) x := Or.inr le_rfl

lemma good_of_O2 {x : ℚ} (hx : x ∈ O2) : Good 0 x := val_of_mem_O2 hx

lemma good_z (a : ℕ) {t : ℤ} (ht : t ∈ easyPts a) : Good (-((a : ℤ) + 1)) (-(t : ℚ) / alpha a) := by
  right
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast (mem_easyPts.1 ht).1
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  rw [padicValRat.div (neg_ne_zero.2 ht0) (alpha_ne_zero a), padicValRat.neg, padicValRat.of_int,
    alpha, padicValRat.pow, h2]
  push_cast
  omega

lemma coeff_Y (m : ℕ) (y : ℕ → ℚ) (k : ℕ) :
    (∑ i ∈ Finset.range m, C (y i) * X ^ i : ℚ[X]).coeff k = if k < m then y k else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma coeff_diff (a : ℕ) (q : ℕ → ℕ) (t : ℤ) (F : ℚ[X]) (y : ℕ → ℚ) (j : ℕ) :
    (Rt a q t F - RtOfData a q t y).coeff j = if j < orderAt q t then
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((zoom a t F).coeff x.1 -
        (if x.1 < orderAt q t then y x.1 else 0)) * PowerSeries.coeff x.2 (invZoomEt a q t)
      else 0 := by
  unfold Rt RtOfData
  rw [coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hj
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_Y, sub_mul]
  · simp

lemma partD (a : ℕ) (q : ℕ → ℕ) (F : ℚ[X])
    (hdeg : F.degree < ((∑ t ∈ easyPts a, orderAt q t : ℕ) : WithBot ℕ)) :
    ∀ (p : ℤ) (pt : ℤ → ℤ) (y : ℤ → ℕ → ℚ),
      (∀ t ∈ easyPts a,
        p - padicValRat 2 ((Et a q t).eval 0) + (orderAt q t : ℤ) * ((a : ℤ) + 1) ≤ pt t) →
      (∀ t ∈ easyPts a, ∀ k < orderAt q t, ratCongr (pt t) (y t k) ((zoom a t F).coeff k)) →
      ratCongr p (F.eval 0)
        (∑ t ∈ easyPts a, (Et a q t).eval 0 * (RtOfData a q t (y t)).eval (-(t : ℚ) / alpha a)) := by
  intro p pt y hpt hy
  show Good p _
  rw [partA a q F hdeg, ← Finset.sum_sub_distrib]
  apply good_sum
  intro t ht
  rw [← mul_sub, ← eval_sub]
  -- every coefficient of the difference is good
  have hcoeff : ∀ j, Good (pt t) ((Rt a q t F - RtOfData a q t (y t)).coeff j) := by
    intro j
    rw [coeff_diff]
    split_ifs with hj
    · apply good_sum
      intro x hx
      have hx1 : x.1 < orderAt q t := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        omega
      rw [if_pos hx1]
      have h1 : Good (pt t) ((zoom a t F).coeff x.1 - y t x.1) := by
        have := good_neg (hy t ht x.1 hx1)
        simpa [Good, neg_sub] using this
      have := good_mul h1 (good_of_O2 (coeff_invZoomEt_mem a q ht x.2))
      simpa using this
    · exact good_zero _
  have hval : Good (pt t - (orderAt q t : ℤ) * ((a : ℤ) + 1))
      ((Rt a q t F - RtOfData a q t (y t)).eval (-(t : ℚ) / alpha a)) := by
    rw [eval_eq_sum_range]
    apply good_sum
    intro j _
    by_cases hj : j < orderAt q t
    · have h1 := good_mul (hcoeff j) (good_pow (good_z a ht) j)
      refine good_mono ?_ h1
      have : (j : ℤ) * ((a : ℤ) + 1) ≤ (orderAt q t : ℤ) * ((a : ℤ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hj.le
      nlinarith
    · have h0 : (Rt a q t F - RtOfData a q t (y t)).coeff j = 0 := by
        rw [coeff_diff, if_neg hj]
      rw [h0, zero_mul]
      exact good_zero _
  have := good_mul (good_self ((Et a q t).eval 0)) hval
  refine good_mono ?_ this
  have := hpt t ht
  omega

/-! ### Part (c): the exact valuation -/

lemma v_two_mul {w : ℤ} (hw : w ≠ 0) : padicValInt 2 (2 * w) = padicValInt 2 w + 1 := by
  rw [mul_comm]
  have := padicValInt_mul_eq_succ (p := 2) w hw
  simpa using this

lemma v_two_mul_add_one (w : ℤ) : padicValInt 2 (2 * w + 1) = 0 :=
  padicValInt.eq_zero_of_not_dvd (by push_cast; omega)

lemma gridS_zero : gridS 0 = {-1, 0} := by
  ext x; simp [gridS]; omega

lemma card_gridS (b : ℕ) : (gridS b).card = 2 ^ (b + 1) := by
  rw [gridS, Int.card_Ico]
  have : (2 : ℤ) ^ b - -2 ^ b = ((2 ^ (b + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

lemma gridS_succ_sum {M : Type*} [AddCommMonoid M] (b : ℕ) (g : ℤ → M) :
    ∑ x ∈ gridS (b + 1), g x = ∑ w ∈ gridS b, g (2 * w) + ∑ w ∈ gridS b, g (2 * w + 1) := by
  have hinj1 : Function.Injective (fun w : ℤ => 2 * w) := fun x y h => by
    simp only at h; omega
  have hinj2 : Function.Injective (fun w : ℤ => 2 * w + 1) := fun x y h => by
    simp only at h; omega
  have hdisj : Disjoint ((gridS b).map ⟨_, hinj1⟩) ((gridS b).map ⟨_, hinj2⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    obtain ⟨u, _, rfl⟩ := hx1
    obtain ⟨w, _, hw⟩ := hx2
    omega
  have hunion : gridS (b + 1) = (gridS b).map ⟨_, hinj1⟩ ∪ (gridS b).map ⟨_, hinj2⟩ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, mem_gridS]
    constructor
    · intro hx
      push_cast [pow_succ] at hx
      rcases Int.emod_two_eq_zero_or_one x with h | h
      · left; exact ⟨x / 2, by omega, by omega⟩
      · right; exact ⟨x / 2, by omega, by omega⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> push_cast [pow_succ] <;> omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

lemma level_count (b : ℕ) (φ : ℕ → ℚ) :
    ∑ w ∈ gridS b, (if w ≠ 0 then φ (padicValInt 2 w) else 0) =
      ∑ k ∈ Finset.range (b + 1), (2 : ℚ) ^ b / 2 ^ k * φ k := by
  induction b generalizing φ with
  | zero =>
    rw [gridS_zero]
    have : padicValInt 2 (-1) = 0 := by simp [padicValInt]
    simp [this]
  | succ b ih =>
    rw [gridS_succ_sum]
    have h1 : ∀ w ∈ gridS b, (if 2 * w ≠ 0 then φ (padicValInt 2 (2 * w)) else 0) =
        if w ≠ 0 then (fun k => φ (k + 1)) (padicValInt 2 w) else 0 := by
      intro w _
      by_cases hw : w = 0
      · simp [hw]
      · rw [if_pos (by omega), if_pos hw, v_two_mul hw]
    have h2 : ∀ w ∈ gridS b, (if 2 * w + 1 ≠ 0 then φ (padicValInt 2 (2 * w + 1)) else 0) =
        φ 0 := by
      intro w _; rw [if_pos (by omega), v_two_mul_add_one]
    have ih' := ih (fun k => φ (k + 1))
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    beta_reduce at ih' ⊢
    rw [ih', Finset.sum_const, card_gridS b, Finset.sum_range_succ' _ (b + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    · simp [nsmul_eq_mul]

lemma sum_ne_one (c : ℕ) (s : ℤ) (hs : s ∈ gridS c) :
    ∑ w ∈ gridS c, (if w ≠ s then (1 : ℚ) else 0) = 2 ^ (c + 1) - 1 := by
  rw [Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem hs, card_gridS]
  have : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
  push_cast [Nat.cast_sub this]
  ring

lemma L3 (c : ℕ) (s : ℤ) (hs : s ∈ gridS c) :
    ∑ w ∈ gridS c, (if w ≠ s then (padicValInt 2 (s - w) : ℚ) else 0) = 2 ^ (c + 1) - c - 2 := by
  induction c generalizing s with
  | zero =>
    rw [gridS_zero] at hs ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  | succ c ih =>
    rw [gridS_succ_sum]
    rcases Int.emod_two_eq_zero_or_one s with h | h
    · obtain ⟨x, rfl⟩ : ∃ x, s = 2 * x := ⟨s / 2, by omega⟩
      have hx : x ∈ gridS c := by
        rw [mem_gridS] at hs ⊢; push_cast [pow_succ] at hs; omega
      have h1 : ∀ w ∈ gridS c, (if 2 * w ≠ 2 * x then (padicValInt 2 (2 * x - 2 * w) : ℚ) else 0) =
          (if w ≠ x then (padicValInt 2 (x - w) : ℚ) else 0) + (if w ≠ x then 1 else 0) := by
        intro w _
        by_cases hw : w = x
        · simp [hw]
        · rw [if_pos (by omega), if_pos hw, if_pos hw, show 2 * x - 2 * w = 2 * (x - w) by ring,
            v_two_mul (sub_ne_zero.2 (Ne.symm hw))]
          push_cast; ring
      have h2 : ∀ w ∈ gridS c, (if 2 * w + 1 ≠ 2 * x then
          (padicValInt 2 (2 * x - (2 * w + 1)) : ℚ) else 0) = 0 := by
        intro w _
        rw [if_pos (by omega), show 2 * x - (2 * w + 1) = 2 * (x - w - 1) + 1 by ring,
          v_two_mul_add_one]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih x hx,
        sum_ne_one c x hx, Finset.sum_const_zero, add_zero]
      push_cast; ring
    · obtain ⟨x, rfl⟩ : ∃ x, s = 2 * x + 1 := ⟨s / 2, by omega⟩
      have hx : x ∈ gridS c := by
        rw [mem_gridS] at hs ⊢; push_cast [pow_succ] at hs; omega
      have h1 : ∀ w ∈ gridS c, (if 2 * w ≠ 2 * x + 1 then
          (padicValInt 2 (2 * x + 1 - 2 * w) : ℚ) else 0) = 0 := by
        intro w _
        rw [if_pos (by omega), show 2 * x + 1 - 2 * w = 2 * (x - w) + 1 by ring,
          v_two_mul_add_one]
        simp
      have h2 : ∀ w ∈ gridS c, (if 2 * w + 1 ≠ 2 * x + 1 then
          (padicValInt 2 (2 * x + 1 - (2 * w + 1)) : ℚ) else 0) =
          (if w ≠ x then (padicValInt 2 (x - w) : ℚ) else 0) + (if w ≠ x then 1 else 0) := by
        intro w _
        by_cases hw : w = x
        · simp [hw]
        · rw [if_pos (by omega), if_pos hw, if_pos hw,
            show 2 * x + 1 - (2 * w + 1) = 2 * (x - w) by ring,
            v_two_mul (sub_ne_zero.2 (Ne.symm hw))]
          push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih x hx,
        sum_ne_one c x hx, Finset.sum_const_zero, zero_add]
      push_cast; ring

lemma geom_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℚ) + 1) / 2 ^ (k + 1) = 2 - ((n : ℚ) + 2) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

lemma sum_Icc_eq (n : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

noncomputable def Wsum (a : ℕ) (q : ℕ → ℕ) (t : ℤ) : ℚ :=
  ∑ t' ∈ gridS a, if t' ≠ 0 ∧ t' ≠ t then
    (q (padicValInt 2 t') : ℚ) * ((padicValInt 2 t' : ℚ) - padicValInt 2 (t - t')) else 0

lemma Wsum_formula (a : ℕ) : ∀ (q : ℕ → ℕ) (t : ℤ), t ∈ easyPts a →
    Wsum a q t = -((2 : ℚ) ^ (a - padicValInt 2 t) * ∑ j ∈ Finset.Icc 1 (a - padicValInt 2 t),
      ((j : ℚ) / 2 ^ j) * ((q (padicValInt 2 t) : ℚ) - q (padicValInt 2 t + j))) := by
  induction a with
  | zero =>
    intro q t ht
    have : t = -1 := by rw [mem_easyPts] at ht; simp at ht; omega
    subst this
    simp [Wsum, gridS_zero]
  | succ a ih =>
    intro q t ht
    unfold Wsum
    rw [gridS_succ_sum]
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      have hs0 : s ≠ 0 := by rintro rfl; simp [mem_easyPts] at ht
      have hs : s ∈ easyPts a := by
        rw [mem_easyPts] at ht ⊢; push_cast [pow_succ] at ht; omega
      have hv : padicValInt 2 (2 * s) = padicValInt 2 s + 1 := v_two_mul hs0
      have h1 : ∀ w ∈ gridS a, (if 2 * w ≠ 0 ∧ 2 * w ≠ 2 * s then
          (q (padicValInt 2 (2 * w)) : ℚ) * ((padicValInt 2 (2 * w) : ℚ) -
            padicValInt 2 (2 * s - 2 * w)) else 0) =
          (if w ≠ 0 ∧ w ≠ s then ((fun k => q (k + 1)) (padicValInt 2 w) : ℚ) *
            ((padicValInt 2 w : ℚ) - padicValInt 2 (s - w)) else 0) := by
        intro w _
        by_cases hw : w ≠ 0 ∧ w ≠ s
        · rw [if_pos ⟨by omega, by omega⟩, if_pos hw, v_two_mul hw.1,
            show 2 * s - 2 * w = 2 * (s - w) by ring, v_two_mul (sub_ne_zero.2 (Ne.symm hw.2))]
          push_cast; ring
        · rw [if_neg (by omega), if_neg hw]
      have h2 : ∀ w ∈ gridS a, (if 2 * w + 1 ≠ 0 ∧ 2 * w + 1 ≠ 2 * s then
          (q (padicValInt 2 (2 * w + 1)) : ℚ) * ((padicValInt 2 (2 * w + 1) : ℚ) -
            padicValInt 2 (2 * s - (2 * w + 1))) else 0) = 0 := by
        intro w _
        rw [v_two_mul_add_one, show 2 * s - (2 * w + 1) = 2 * (s - w - 1) + 1 by ring,
          v_two_mul_add_one]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
      have := ih (fun k => q (k + 1)) s hs
      unfold Wsum at this
      rw [this, hv]
      have e1 : a + 1 - (padicValInt 2 s + 1) = a - padicValInt 2 s := by omega
      rw [e1]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show padicValInt 2 s + j + 1 = padicValInt 2 s + 1 + j by omega]
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      have hs : s ∈ gridS a := by
        rw [mem_easyPts] at ht; rw [mem_gridS]; push_cast [pow_succ] at ht; omega
      have hv : padicValInt 2 (2 * s + 1) = 0 := v_two_mul_add_one s
      have h1 : ∀ w ∈ gridS a, (if 2 * w ≠ 0 ∧ 2 * w ≠ 2 * s + 1 then
          (q (padicValInt 2 (2 * w)) : ℚ) * ((padicValInt 2 (2 * w) : ℚ) -
            padicValInt 2 (2 * s + 1 - 2 * w)) else 0) =
          (if w ≠ 0 then (fun k => (q (k + 1) : ℚ) * ((k : ℚ) + 1)) (padicValInt 2 w)
            else 0) := by
        intro w _
        by_cases hw : w = 0
        · simp [hw]
        · rw [if_pos ⟨by omega, by omega⟩, if_pos hw, v_two_mul hw,
            show 2 * s + 1 - 2 * w = 2 * (s - w) + 1 by ring, v_two_mul_add_one]
          push_cast; ring
      have h2 : ∀ w ∈ gridS a, (if 2 * w + 1 ≠ 0 ∧ 2 * w + 1 ≠ 2 * s + 1 then
          (q (padicValInt 2 (2 * w + 1)) : ℚ) * ((padicValInt 2 (2 * w + 1) : ℚ) -
            padicValInt 2 (2 * s + 1 - (2 * w + 1))) else 0) =
          -(q 0 : ℚ) * ((if w ≠ s then (padicValInt 2 (s - w) : ℚ) else 0) +
            (if w ≠ s then 1 else 0)) := by
        intro w _
        by_cases hw : w = s
        · simp [hw]
        · rw [if_pos ⟨by omega, by omega⟩, if_pos hw, if_pos hw, v_two_mul_add_one,
            show 2 * s + 1 - (2 * w + 1) = 2 * (s - w) by ring,
            v_two_mul (sub_ne_zero.2 (Ne.symm hw))]
          push_cast; ring
      have hlc := level_count a (fun k => (q (k + 1) : ℚ) * ((k : ℚ) + 1))
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
      beta_reduce at hlc ⊢
      rw [hlc, ← Finset.mul_sum,
        Finset.sum_add_distrib, L3 a s hs, sum_ne_one a s hs, hv, Nat.sub_zero, sum_Icc_eq]
      simp only [zero_add]
      have e : ∑ k ∈ Finset.range (a + 1), ((((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1)) *
            ((q 0 : ℚ) - q (k + 1))) =
          (q 0 : ℚ) * ∑ k ∈ Finset.range (a + 1), ((k : ℚ) + 1) / 2 ^ (k + 1) -
            ∑ k ∈ Finset.range (a + 1), ((k : ℚ) + 1) / 2 ^ (k + 1) * (q (k + 1) : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [e, geom_sum, mul_sub, Finset.mul_sum]
      have e2 : ∀ k ∈ Finset.range (a + 1), (2 : ℚ) ^ (a + 1) *
          (((k : ℚ) + 1) / 2 ^ (k + 1) * (q (k + 1) : ℚ)) =
          (2 : ℚ) ^ a / 2 ^ k * ((q (k + 1) : ℚ) * ((k : ℚ) + 1)) := by
        intro k _
        rw [pow_succ, pow_succ]
        field_simp
      rw [Finset.sum_congr rfl e2]
      push_cast
      field_simp
      ring


lemma padicValRat_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat 2 (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, padicValRat.mul (hf i (Finset.mem_cons_self _ _))
      (Finset.prod_ne_zero_iff.2 fun j hj => hf j (Finset.mem_cons_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)]

lemma val_Et (a : ℕ) (q : ℕ → ℕ) {t : ℤ} (ht : t ∈ easyPts a) :
    ((padicValRat 2 ((Et a q t).eval 0) : ℤ) : ℚ) = Wsum a q t := by
  have hEt : (Et a q t).eval 0 = ∏ t' ∈ (easyPts a).erase t,
      (((t : ℚ) - t')⁻¹ * (-(t' : ℚ))) ^ orderAt q t' := by
    unfold Et
    rw [eval_prod]
    refine Finset.prod_congr rfl fun t' _ => ?_
    simp
  have hne : ∀ t' ∈ (easyPts a).erase t,
      (((t : ℚ) - t')⁻¹ * (-(t' : ℚ))) ^ orderAt q t' ≠ 0 := by
    intro t' ht'
    have h1 : t' ≠ t := (Finset.mem_erase.1 ht').1
    have h2 : t' ≠ 0 := (mem_easyPts.1 (Finset.mem_of_mem_erase ht')).1
    apply pow_ne_zero
    apply mul_ne_zero
    · apply inv_ne_zero; rw [sub_ne_zero]; exact_mod_cast h1.symm
    · apply neg_ne_zero.2; exact_mod_cast h2
  rw [hEt, padicValRat_prod _ _ hne]
  unfold Wsum
  rw [← Finset.sum_filter]
  have hfilt : (gridS a).filter (fun t' => t' ≠ 0 ∧ t' ≠ t) = (easyPts a).erase t := by
    ext x; simp only [easyPts, Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hfilt]
  push_cast
  refine Finset.sum_congr rfl fun t' ht' => ?_
  have h1 : t' ≠ t := (Finset.mem_erase.1 ht').1
  have h2 : t' ≠ 0 := (mem_easyPts.1 (Finset.mem_of_mem_erase ht')).1
  have h3 : (t : ℚ) - t' = ((t - t' : ℤ) : ℚ) := by push_cast; ring
  have h4 : ((t - t' : ℤ) : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h1.symm
  have h5 : (-(t' : ℚ)) = ((-t' : ℤ) : ℚ) := by push_cast; ring
  have h5' : ((-t' : ℤ) : ℚ) ≠ 0 := by exact_mod_cast neg_ne_zero.2 h2
  rw [h3, h5, padicValRat.pow, padicValRat.mul (inv_ne_zero h4) h5', padicValRat.inv,
    padicValRat.of_int, padicValRat.of_int]
  have h6 : padicValInt 2 (-t') = padicValInt 2 t' := by simp [padicValInt]
  rw [h6]
  unfold orderAt
  push_cast
  ring

lemma partC (a : ℕ) (q : ℕ → ℕ) (hq : Antitone q) (t : ℤ) (ht : t ∈ easyPts a) :
    -((padicValRat 2 ((Et a q t).eval 0) : ℤ) : ℚ) =
          (2 : ℚ) ^ (a - padicValInt 2 t) * ∑ j ∈ Finset.Icc 1 (a - padicValInt 2 t),
            ((j : ℚ) / 2 ^ j) * ((q (padicValInt 2 t) : ℚ) - q (padicValInt 2 t + j)) ∧
        0 ≤ -((padicValRat 2 ((Et a q t).eval 0) : ℤ) : ℚ) := by
  have h := val_Et a q ht
  rw [Wsum_formula a q t ht] at h
  have h' : -((padicValRat 2 ((Et a q t).eval 0) : ℤ) : ℚ) =
      (2 : ℚ) ^ (a - padicValInt 2 t) * ∑ j ∈ Finset.Icc 1 (a - padicValInt 2 t),
        ((j : ℚ) / 2 ^ j) * ((q (padicValInt 2 t) : ℚ) - q (padicValInt 2 t + j)) := by
    rw [h, neg_neg]
  refine ⟨h', ?_⟩
  rw [h']
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (by positivity)
  have := hq (Nat.le_add_right (padicValInt 2 t) j)
  rw [sub_nonneg]; exact_mod_cast this

end P2M_507d6c77

theorem solution (a : ℕ) (q : ℕ → ℕ) (hq : Antitone q)
    (F : ℚ[X]) (hdeg : F.degree < ((∑ t ∈ easyPts a, orderAt q t : ℕ) : WithBot ℕ)) :
    F.eval 0 = ∑ t ∈ easyPts a, (Et a q t).eval 0 * (Rt a q t F).eval (-(t : ℚ) / alpha a) ∧
    (∀ t ∈ easyPts a, PowerSeries.constantCoeff (invZoomEt a q t) = 1 ∧
      ∀ k, ¬ 2 ∣ (PowerSeries.coeff k (invZoomEt a q t)).den) ∧
    (∀ t ∈ easyPts a,
      -((padicValRat 2 ((Et a q t).eval 0) : ℤ) : ℚ) =
          (2 : ℚ) ^ (a - padicValInt 2 t) * ∑ j ∈ Finset.Icc 1 (a - padicValInt 2 t),
            ((j : ℚ) / 2 ^ j) * ((q (padicValInt 2 t) : ℚ) - q (padicValInt 2 t + j)) ∧
        0 ≤ -((padicValRat 2 ((Et a q t).eval 0) : ℤ) : ℚ)) ∧
    (∀ (p : ℤ) (pt : ℤ → ℤ) (y : ℤ → ℕ → ℚ),
      (∀ t ∈ easyPts a,
        p - padicValRat 2 ((Et a q t).eval 0) + (orderAt q t : ℤ) * ((a : ℤ) + 1) ≤ pt t) →
      (∀ t ∈ easyPts a, ∀ k < orderAt q t, ratCongr (pt t) (y t k) ((zoom a t F).coeff k)) →
      ratCongr p (F.eval 0)
        (∑ t ∈ easyPts a, (Et a q t).eval 0 * (RtOfData a q t (y t)).eval (-(t : ℚ) / alpha a))) :=
  ⟨P2M_507d6c77.partA a q F hdeg, fun t ht => P2M_507d6c77.partB a q t ht,
    fun t ht => P2M_507d6c77.partC a q hq t ht, P2M_507d6c77.partD a q F hdeg⟩
