-- Prove2me | solution 1 for LowErrExt.lemma_3_30
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:40:03.797915+00:00
-- url     : https://prove2.me/submissions/e8e68fd5-6e2e-4f2c-9448-a25460ccc544

import Mathlib
import Definitions.hex_91.hex_7b.Def_FuzzyExtractors_Hamming_Basic
import Definitions.hex_b9.hex_4f.Def_LowErrExt_bias
import Definitions.hex_59.hex_5b.Def_LowErrExt_IsAffineSource

set_option autoImplicit false

namespace LE330
open LowErrExt

variable {n : ℕ}

/-- the character `(-1)^{⟨x,y⟩}` -/
noncomputable def e (x y : Fin n → ZMod 2) : ℝ := (-1 : ℝ) ^ (ip x y).val

lemma pow_val_add (a b : ZMod 2) : (-1 : ℝ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  have h : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two (R := ℝ) (n := (a + b).val),
    neg_one_pow_eq_pow_mod_two (R := ℝ) (n := a.val + b.val), h]

lemma ip_add_left (x x' y : Fin n → ZMod 2) : ip (x + x') y = ip x y + ip x' y := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_add_right (x y y' : Fin n → ZMod 2) : ip x (y + y') = ip x y + ip x y' := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_comm (x y : Fin n → ZMod 2) : ip x y = ip y x := by
  simp [ip, mul_comm]

lemma e_add_left (x x' y : Fin n → ZMod 2) : e (x + x') y = e x y * e x' y := by
  unfold e; rw [ip_add_left, pow_val_add]

lemma e_add_right (x y y' : Fin n → ZMod 2) : e x (y + y') = e x y * e x y' := by
  unfold e; rw [ip_add_right, pow_val_add]

lemma e_comm (x y : Fin n → ZMod 2) : e x y = e y x := by unfold e; rw [ip_comm]

lemma e_cases (x y : Fin n → ZMod 2) : e x y = 1 ∨ e x y = -1 := neg_one_pow_eq_or ℝ _

lemma e_sq (x y : Fin n → ZMod 2) : e x y * e x y = 1 := by
  rcases e_cases x y with h | h <;> rw [h] <;> norm_num

lemma e_zero_left (y : Fin n → ZMod 2) : e 0 y = 1 := by simp [e, ip]

lemma e_zero_right (x : Fin n → ZMod 2) : e x 0 = 1 := by simp [e, ip]

lemma card_cube : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by simp [ZMod.card]

lemma orth (w : Fin n → ZMod 2) : ∑ z, e z w = if w = 0 then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hw : w = 0
  · subst hw
    simp only [e_zero_right, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_cube
  · rw [if_neg hw]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    have hi1 : w i = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hi
    have hd : e (Pi.single i 1) w = -1 := by
      have : ip (Pi.single i 1) w = 1 := by
        unfold ip
        rw [Finset.sum_eq_single i]
        · simp [hi1]
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
      unfold e; rw [this]; simp [ZMod.val_one]
    have hS : ∑ z, e z w = -∑ z, e z w := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ ?_
      intro z
      simp only [Equiv.coe_addRight]
      rw [e_add_left, hd]; ring
    linarith

lemma add_eq_zero_iff' (y y' : Fin n → ZMod 2) : y' + y = 0 ↔ y' = y := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro hh; funext i; exact (h _ _).1 (congrFun hh i)
  · intro hh; funext i; exact (h _ _).2 (congrFun hh i)

lemma orth2 (y' y : Fin n → ZMod 2) :
    ∑ z, e z y' * e z y = if y' = y then (2 : ℝ) ^ n else 0 := by
  simp only [← e_add_right, orth, add_eq_zero_iff']

lemma orth2' (x' x : Fin n → ZMod 2) :
    ∑ y, e x' y * e x y = if x' = x then (2 : ℝ) ^ n else 0 := by
  rw [← orth2 x' x]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [e_comm x' y, e_comm x y]

/-- Parseval. -/
lemma parseval (g : (Fin n → ZMod 2) → ℝ) :
    ∑ y, (∑ x, g x * e x y) ^ 2 = 2 ^ n * ∑ x, g x ^ 2 := by
  classical
  calc ∑ y, (∑ x, g x * e x y) ^ 2
      = ∑ y, ∑ x, ∑ x', (g x * g x') * (e x y * e x' y) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
        ring
    _ = ∑ x, ∑ x', (g x * g x') * ∑ y, e x y * e x' y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ x, g x * g x * 2 ^ n := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [orth2']
        rw [Finset.sum_eq_single x]
        · rw [if_pos rfl]
        · intro x' _ hx'; rw [if_neg (fun h => hx' h.symm)]; ring
        · simp
    _ = 2 ^ n * ∑ x, g x ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); ring


section main
variable (X : PMF (Fin n → ZMod 2))

noncomputable def Xh (y : Fin n → ZMod 2) : ℝ := ∑ x, (X x).toReal * e x y

lemma bias_eq (Y : PMF (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    bias Y y = |∑ x, (Y x).toReal * e x y| := by
  unfold bias e; rw [tsum_fintype]

lemma sum_X : ∑ x, (X x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top X a)]
  have : ∑ a, X a = 1 := by rw [← PMF.tsum_coe X, tsum_fintype]
  rw [this]; simp

lemma Xh_zero : Xh X 0 = 1 := by simp [Xh, e_zero_right, sum_X]

lemma const_on_supp (y : Fin n → ZMod 2) (h : |Xh X y| = 1) (x : Fin n → ZMod 2)
    (hx : X x ≠ 0) : e x y = Xh X y := by
  have hpx : 0 < (X x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top X x)
  have hp : ∀ z, 0 ≤ (X z).toReal := fun z => ENNReal.toReal_nonneg
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h with h1 | h1
  · have hz : ∑ z, (X z).toReal * (1 - e z y) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_X]
      unfold Xh at h1; linarith
    have hnn : ∀ z ∈ Finset.univ, 0 ≤ (X z).toReal * (1 - e z y) := by
      intro z _
      rcases e_cases z y with hh | hh <;> rw [hh] <;> nlinarith [hp z]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  · have hz : ∑ z, (X z).toReal * (1 + e z y) = 0 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, sum_X]
      unfold Xh at h1; linarith
    have hnn : ∀ z ∈ Finset.univ, 0 ≤ (X z).toReal * (1 + e z y) := by
      intro z _
      rcases e_cases z y with hh | hh <;> rw [hh] <;> nlinarith [hp z]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith

end main

/-- character sum over a finite set closed under addition -/
lemma char_sum (S : Finset (Fin n → ZMod 2)) (hadd : ∀ y ∈ S, ∀ y' ∈ S, y + y' ∈ S)
    (d : Fin n → ZMod 2) :
    ∑ y ∈ S, e d y = if (∀ y ∈ S, e d y = 1) then (S.card : ℝ) else 0 := by
  by_cases h : ∀ y ∈ S, e d y = 1
  · rw [if_pos h, Finset.sum_congr rfl h]; simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨y0, hy0, hne⟩ := h
    have hm : e d y0 = -1 := by rcases e_cases d y0 with hh | hh; exact absurd hh hne; exact hh
    have hy00 : y0 + y0 = 0 := (add_eq_zero_iff' y0 y0).2 rfl
    have hS : ∑ y ∈ S, e d y = -∑ y ∈ S, e d y := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun y => y + y0) (fun y => y + y0) ?_ ?_ ?_ ?_ ?_
      · intro y hy; exact hadd y hy y0 hy0
      · intro y hy; exact hadd y hy y0 hy0
      · intro y _; rw [add_assoc, hy00, add_zero]
      · intro y _; rw [add_assoc, hy00, add_zero]
      · intro y _; rw [e_add_right, hm]; ring
    linarith

lemma natcard_eq {α : Type} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    Nat.card S = (Finset.univ.filter (· ∈ S)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end LE330

open LowErrExt FuzzyExtractors.Hamming LE330 in
theorem solution {n : ℕ} (X : PMF (Fin n → ZMod 2)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hX : IsBiasedAffine ε X) :
    ∃ Z : PMF (Fin n → ZMod 2), IsAffineSource Z ∧
      statDist X Z ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ε ∧
      ∀ y : Fin n → ZMod 2, (bias X y = 1 → bias Z y = 1) ∧ (bias X y ≤ ε → bias Z y = 0) := by
  classical
  obtain ⟨x0, hx0⟩ := X.support_nonempty
  have hx0' : X x0 ≠ 0 := (PMF.mem_support_iff _ _).1 hx0
  set S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun y => |Xh X y| = 1) with hS
  have hSmem : ∀ y, y ∈ S ↔ |Xh X y| = 1 := fun y => by simp [hS]
  have hSval : ∀ y ∈ S, Xh X y = e x0 y := fun y hy =>
    (const_on_supp X y ((hSmem y).1 hy) x0 hx0').symm
  have h0S : (0 : Fin n → ZMod 2) ∈ S := by rw [hSmem, Xh_zero]; simp
  have hSadd : ∀ y ∈ S, ∀ y' ∈ S, y + y' ∈ S := by
    intro y hy y' hy'
    rw [hSmem]
    have : Xh X (y + y') = e x0 (y + y') := by
      unfold Xh
      have : ∀ x, (X x).toReal * e x (y + y') = (X x).toReal * e x0 (y + y') := by
        intro x
        by_cases hx : X x = 0
        · rw [hx]; simp
        · rw [e_add_right, e_add_right, const_on_supp X y ((hSmem y).1 hy) x hx,
            const_on_supp X y' ((hSmem y').1 hy') x hx, hSval y hy, hSval y' hy']
      rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.sum_mul, sum_X, one_mul]
    rw [this]
    rcases e_cases x0 (y + y') with h | h <;> rw [h] <;> norm_num
  -- the affine space
  set V : Set (Fin n → ZMod 2) := {z | ∀ y ∈ S, e z y = e x0 y} with hV
  set Vf : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ V) with hVf
  have hx0V : x0 ∈ V := fun y _ => rfl
  have hVfne : Vf.Nonempty := ⟨x0, by simp [hVf, hx0V]⟩
  have hVcoset : IsCoset V := by
    refine ⟨x0, { carrier := {d | ∀ y ∈ S, e d y = 1}
                  zero_mem' := fun y _ => e_zero_left y
                  add_mem' := fun {a b} ha hb y hy => by
                    rw [e_add_left, ha y hy, hb y hy, one_mul]
                  neg_mem' := fun {a} ha y hy => by
                    have h1 : e (a + -a) y = 1 := by rw [add_neg_cancel]; exact e_zero_left y
                    rw [e_add_left, ha y hy, one_mul] at h1
                    exact h1 }, fun z => ?_⟩
    show (∀ y ∈ S, e z y = e x0 y) ↔ ∀ y ∈ S, e (z - x0) y = 1
    have key : ∀ y, e z y = e (z - x0) y * e x0 y := by
      intro y; rw [← e_add_left, sub_add_cancel]
    constructor
    · intro h y hy
      have := h y hy
      rw [key y] at this
      rcases e_cases x0 y with h1 | h1 <;> rw [h1] at this <;> linarith
    · intro h y hy
      rw [key y, h y hy, one_mul]
  -- the candidate density
  set Zr : (Fin n → ZMod 2) → ℝ := fun z => ((2 : ℝ) ^ n)⁻¹ * ∑ y ∈ S, Xh X y * e z y with hZr
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hZr_eq : ∀ z, Zr z = ((2 : ℝ) ^ n)⁻¹ * (if z ∈ V then (S.card : ℝ) else 0) := by
    intro z
    simp only [hZr]
    congr 1
    have h1 : ∑ y ∈ S, Xh X y * e z y = ∑ y ∈ S, e (z + x0) y := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hSval y hy, e_add_left, mul_comm]
    rw [h1, char_sum S hSadd]
    have hiff : (∀ y ∈ S, e (z + x0) y = 1) ↔ z ∈ V := by
      constructor
      · intro h y hy
        have := h y hy
        rw [e_add_left] at this
        rcases e_cases x0 y with h1 | h1 <;> rw [h1] at this ⊢ <;> linarith
      · intro h y hy
        rw [e_add_left, h y hy, e_sq]
    simp only [hiff]
  have hZr_hat : ∀ y, ∑ z, Zr z * e z y = if y ∈ S then Xh X y else 0 := by
    intro y
    simp only [hZr, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, orth2, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' S y]
    split_ifs
    · field_simp
    · simp
  have hZr_sum : ∑ z, Zr z = 1 := by
    have := hZr_hat 0
    simp only [e_zero_right, mul_one, if_pos h0S, Xh_zero] at this
    exact this
  have hcard : ((2 : ℝ) ^ n)⁻¹ * (S.card : ℝ) * (Vf.card : ℝ) = 1 := by
    rw [← hZr_sum]
    simp only [hZr_eq, ← Finset.mul_sum]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hVfpos : (0 : ℝ) < Vf.card := by exact_mod_cast hVfne.card_pos
  have hcoef : ((2 : ℝ) ^ n)⁻¹ * (S.card : ℝ) = (Vf.card : ℝ)⁻¹ := by
    field_simp at hcard ⊢; linarith
  -- the affine source
  set Z : PMF (Fin n → ZMod 2) := PMF.uniformOfFinset Vf hVfne with hZ
  have hZreal : ∀ z, (Z z).toReal = Zr z := by
    intro z
    rw [hZ, PMF.uniformOfFinset_apply, hZr_eq]
    by_cases hz : z ∈ V
    · have : z ∈ Vf := by simp [hVf, hz]
      rw [if_pos this, if_pos hz, hcoef, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · have : z ∉ Vf := by simp [hVf, hz]
      rw [if_neg this, if_neg hz]; simp
  have hZbias : ∀ y, bias Z y = |if y ∈ S then Xh X y else 0| := by
    intro y
    rw [bias_eq, ← hZr_hat y]
    simp only [hZreal]
  have hXbias : ∀ y, bias X y = |Xh X y| := fun y => bias_eq X y
  refine ⟨Z, ⟨V, hVcoset, fun z => ?_⟩, ?_, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hZ, PMF.uniformOfFinset_apply, natcard_eq V]
    by_cases hz : z ∈ V
    · have : z ∈ Vf := by simp [hVf, hz]
      rw [if_pos this, Set.indicator_of_mem hz]
    · have : z ∉ Vf := by simp [hVf, hz]
      rw [if_neg this, Set.indicator_of_notMem hz]
  · -- statistical distance
    unfold statDist
    rw [tsum_fintype]
    simp only [hZreal]
    set Dd : (Fin n → ZMod 2) → ℝ := fun x => (X x).toReal - Zr x with hD
    have hDh : ∀ y, ∑ x, Dd x * e x y = Xh X y - (if y ∈ S then Xh X y else 0) := by
      intro y
      simp only [hD, sub_mul, Finset.sum_sub_distrib, hZr_hat]
      rfl
    have hDle : ∀ y, (∑ x, Dd x * e x y) ^ 2 ≤ ε ^ 2 := by
      intro y
      rw [hDh]
      by_cases hy : y ∈ S
      · rw [if_pos hy, sub_self]; nlinarith [sq_nonneg ε]
      · rw [if_neg hy, sub_zero]
        have hb : |Xh X y| ≤ ε := by
          rcases hX y with h1 | h1
          · exact absurd ((hSmem y).2 (by rw [← hXbias]; exact h1)) hy
          · rw [← hXbias]; exact h1
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hpar := parseval Dd
    have hsumsq : ∑ x, Dd x ^ 2 ≤ ε ^ 2 := by
      have h1 : ∑ y : Fin n → ZMod 2, (∑ x, Dd x * e x y) ^ 2 ≤ 2 ^ n * ε ^ 2 := by
        calc ∑ y : Fin n → ZMod 2, (∑ x, Dd x * e x y) ^ 2
            ≤ ∑ _y : Fin n → ZMod 2, ε ^ 2 := Finset.sum_le_sum (fun y _ => hDle y)
          _ = 2 ^ n * ε ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
      rw [hpar] at h1
      exact le_of_mul_le_mul_left h1 h2n
    have hcs : (∑ x, |Dd x|) ^ 2 ≤ 2 ^ n * ε ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun x => |Dd x|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs, card_cube] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsumsq h2n.le)
    have hrp : ((2 : ℝ) ^ ((n : ℝ) / 2) * ε) ^ 2 = 2 ^ n * ε ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
      have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hpos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ε := by positivity
    have hsum0 : 0 ≤ ∑ x, |Dd x| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
    have hfin : ∑ x, |Dd x| ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ε := by
      rw [← hrp] at hcs
      exact (pow_le_pow_iff_left₀ hsum0 hpos (by norm_num)).1 hcs
    linarith
  · have hy : y ∈ S := (hSmem y).2 (by rw [← hXbias]; exact h)
    rw [hZbias, if_pos hy, ← hXbias]; exact h
  · have hy : y ∉ S := by
      intro hy
      have := (hSmem y).1 hy
      rw [← hXbias] at this
      linarith
    rw [hZbias, if_neg hy, abs_zero]
