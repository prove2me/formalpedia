-- Prove2me | solution 1 for OneBitRenyi.proposition_8_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:09:28.666599+00:00
-- url     : https://prove2.me/submissions/33138e7d-6800-4a28-adf6-3866c3604ab8

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open OneBitRenyi

namespace P51

variable {d : ℕ}

/-- letters `(i, ε)` of the free group on `Fin d` -/
abbrev Ltr (d : ℕ) := Fin d × Bool

def iv (a : Ltr d) : Ltr d := (a.1, !a.2)

lemma iv_iv (a : Ltr d) : iv (iv a) = a := by simp [iv]

lemma iv_ne (a : Ltr d) : iv a ≠ a := by
  intro h; have := congrArg Prod.snd h; simp [iv] at this

lemma iv_injective : Function.Injective (iv (d := d)) := fun a b h => by
  rw [← iv_iv a, h, iv_iv]

def ltr (a : Ltr d) : FreeGroup (Fin d) := FreeGroup.mk [a]

lemma ltr_iv (a : Ltr d) : ltr (iv a) = (ltr a)⁻¹ := by
  simp [ltr, iv, FreeGroup.inv_mk, FreeGroup.invRev]

def cone (a : Ltr d) : Set (FreeGroup (Fin d)) := {g | g.toWord.head? = some a}

lemma cone_disj {a b : Ltr d} {g : FreeGroup (Fin d)} (ha : g ∈ cone a) (hb : g ∈ cone b) :
    a = b := by
  simp only [cone, Set.mem_setOf_eq] at ha hb
  rw [ha] at hb; exact Option.some_injective _ hb

lemma toWord_ltr_mul (a : Ltr d) (g : FreeGroup (Fin d)) :
    (ltr a * g).toWord = FreeGroup.reduce (a :: g.toWord) := by
  rw [ltr, FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  rfl

lemma toWord_ltr_mul_of_not {a : Ltr d} {g : FreeGroup (Fin d)}
    (h : g.toWord.head? ≠ some (iv a)) : (ltr a * g).toWord = a :: g.toWord := by
  rw [toWord_ltr_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases hw : g.toWord with _ | ⟨hd, tl⟩
  · rfl
  · rw [hw] at h
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply h
    obtain ⟨i, e⟩ := hd
    obtain ⟨i', e'⟩ := a
    simp only at h1 h2
    subst h1 h2
    simp [iv]

lemma toWord_ltr_mul_of_eq {a : Ltr d} {g : FreeGroup (Fin d)} {tl : List (Ltr d)}
    (h : g.toWord = iv a :: tl) : (ltr a * g).toWord = tl := by
  rw [toWord_ltr_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord, h]
  simp only
  rw [if_pos]
  simp [iv]

/-- ping-pong (2): no cancellation -/
lemma pp2 {a : Ltr d} {g : FreeGroup (Fin d)} (h : g ∉ cone (iv a)) : ltr a * g ∈ cone a := by
  simp only [cone, Set.mem_setOf_eq] at h ⊢
  rw [toWord_ltr_mul_of_not h]; rfl

/-- ping-pong (3): cancellation -/
lemma pp3 {a : Ltr d} {g : FreeGroup (Fin d)} (h : g ∈ cone (iv a)) : ltr a * g ∉ cone a := by
  simp only [cone, Set.mem_setOf_eq] at h ⊢
  rcases hw : g.toWord with _ | ⟨hd, tl⟩
  · rw [hw] at h; simp at h
  · rw [hw] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [toWord_ltr_mul_of_eq hw]
    have hr := (FreeGroup.isReduced_toWord (x := g))
    rw [hw] at hr
    rcases tl with _ | ⟨b, tl'⟩
    · simp
    · simp only [List.head?_cons, Option.some.injEq]
      rintro rfl
      rw [FreeGroup.isReduced_cons_cons] at hr
      have := hr.1 rfl
      simp [iv] at this

open scoped ENNReal

section Abstract
open Classical

variable {Γ : Type*} [Group Γ]

noncomputable def En (φ : Γ → ℂ) : ℝ≥0∞ := ∑' u, ENNReal.ofReal (‖φ u‖ ^ 2)

lemma tsum_trans (w : Γ) (F : Γ → ℝ≥0∞) : ∑' u, F (w * u) = ∑' u, F u :=
  (Equiv.mulLeft w).tsum_eq F

lemma En_trans (w : Γ) (f : Γ → ℂ) : En (fun u => f (w * u)) = En f :=
  tsum_trans w (fun u => ENNReal.ofReal (‖f u‖ ^ 2))

lemma sq3 (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

lemma sq4 (a b c e : ℂ) :
    ‖a + b + c + e‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖e‖ ^ 2) := by
  have h : ‖a + b + c + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ :=
    (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
  have h0 : 0 ≤ ‖a + b + c + e‖ := norm_nonneg _
  have h1 : ‖a + b + c + e‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖e‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖a‖ - ‖e‖), sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖c‖ - ‖e‖)]

lemma cs_sum {ι : Type*} (s : Finset ι) (z g : ι → ℂ) :
    ‖∑ p ∈ s, z p * g p‖ ^ 2 ≤ (∑ p ∈ s, ‖z p‖ ^ 2) * ∑ p ∈ s, ‖g p‖ ^ 2 := by
  have h1 : ‖∑ p ∈ s, z p * g p‖ ≤ ∑ p ∈ s, ‖z p‖ * ‖g p‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun p => ‖z p‖) (fun p => ‖g p‖)
  calc ‖∑ p ∈ s, z p * g p‖ ^ 2 ≤ (∑ p ∈ s, ‖z p‖ * ‖g p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma uniq_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (h : ∀ p ∈ s, ∀ q ∈ s, z p ≠ 0 → z q ≠ 0 → p = q) :
    ‖∑ p ∈ s, z p‖ ^ 2 ≤ ∑ p ∈ s, ‖z p‖ ^ 2 := by
  by_cases hex : ∃ p ∈ s, z p ≠ 0
  · obtain ⟨p, hp, hz⟩ := hex
    rw [Finset.sum_eq_single_of_mem p hp (fun q hq hqp => by
      by_contra hzq; exact hqp (h q hq p hp hzq hz))]
    exact Finset.single_le_sum (f := fun q => ‖z q‖ ^ 2) (fun q _ => by positivity) hp
  · simp only [not_exists, not_and, not_not] at hex
    rw [Finset.sum_eq_zero hex, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

lemma count_le {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (h : ∀ p ∈ s, ∀ q ∈ s, P p → P q → p = q) (a : ℝ≥0∞) :
    ∑ p ∈ s, (if P p then a else 0) ≤ a := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (s.filter P).card ≤ 1 := Finset.card_le_one.mpr (fun p hp q hq => by
    simp only [Finset.mem_filter] at hp hq; exact h p hp.1 q hq.1 hp.2 hq.2)
  calc ((s.filter P).card : ℝ≥0∞) * a ≤ 1 * a := by gcongr; exact_mod_cast this
    _ = a := one_mul a

lemma En_le_sum {ι : Type*} (s : Finset ι) (φ : Γ → ℂ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (g : ι → Γ → ℂ) (h : ∀ u, ‖φ u‖ ^ 2 ≤ ∑ i ∈ s, a i * ‖g i u‖ ^ 2) :
    En φ ≤ ∑ i ∈ s, ENNReal.ofReal (a i) * En (g i) := by
  unfold En
  calc ∑' u, ENNReal.ofReal (‖φ u‖ ^ 2)
      ≤ ∑' u, ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (‖g i u‖ ^ 2) := by
        apply ENNReal.tsum_le_tsum
        intro u
        calc ENNReal.ofReal (‖φ u‖ ^ 2) ≤ ENNReal.ofReal (∑ i ∈ s, a i * ‖g i u‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal (h u)
          _ = ∑ i ∈ s, ENNReal.ofReal (a i * ‖g i u‖ ^ 2) :=
              ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) (by positivity))
          _ = _ := Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_mul (ha i))
    _ = ∑ i ∈ s, ∑' u, ENNReal.ofReal (a i) * ENNReal.ofReal (‖g i u‖ ^ 2) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = _ := Finset.sum_congr rfl (fun i _ => ENNReal.tsum_mul_left)

end Abstract

section Parts

variable {Γ : Type*} [Group Γ]

lemma part00 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → ℂ) (w : ι₁ → ι₂ → Γ)
    (f : Γ → ℂ) (K : ι₁ → ι₂ → Γ → Prop) [∀ x y u, Decidable (K x y u)]
    (hK : ∀ u x y x' y', K x y u → K x' y' u → x = x' ∧ y = y') :
    En (fun u => ∑ x, ∑ y, if K x y u then c x y * f ((w x y)⁻¹ * u) else 0) ≤
      ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have key : ∀ u, ‖∑ x, ∑ y, (if K x y u then c x y * f ((w x y)⁻¹ * u) else 0)‖ ^ 2 ≤
      ∑ p : ι₁ × ι₂, ‖c p.1 p.2‖ ^ 2 * ‖f ((w p.1 p.2)⁻¹ * u)‖ ^ 2 := by
    intro u
    rw [← Fintype.sum_prod_type']
    refine (uniq_sum _ _ ?_).trans (Finset.sum_le_sum fun p _ => ?_)
    · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h1 h2
      have k1 : K x y u := by by_contra hk; simp [hk] at h1
      have k2 : K x' y' u := by by_contra hk; simp [hk] at h2
      obtain ⟨rfl, rfl⟩ := hK u x y x' y' k1 k2; rfl
    · split_ifs
      · rw [norm_mul, mul_pow]
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
  calc _ ≤ ∑ p : ι₁ × ι₂, ENNReal.ofReal (‖c p.1 p.2‖ ^ 2) *
        En (fun u => f ((w p.1 p.2)⁻¹ * u)) :=
        En_le_sum _ _ _ (fun p => by positivity) _ key
    _ = ∑ p : ι₁ × ι₂, ENNReal.ofReal (‖c p.1 p.2‖ ^ 2) * En f := by
        congr 1; ext p; rw [En_trans]
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
        simp only [Fintype.sum_prod_type]

/-- translated counting bound -/
lemma trans_count {ι : Type*} [Fintype ι] (w : ι → Γ) (f : Γ → ℂ) (K : ι → Γ → Prop)
    [∀ p u, Decidable (K p u)] (hK : ∀ h p q, K p (w p * h) → K q (w q * h) → p = q) :
    ∑ p, En (fun u => if K p u then f ((w p)⁻¹ * u) else 0) ≤ En f := by
  unfold En
  calc ∑ p, ∑' u, ENNReal.ofReal (‖(if K p u then f ((w p)⁻¹ * u) else 0)‖ ^ 2)
      = ∑ p, ∑' h, ENNReal.ofReal
          (‖(if K p (w p * h) then f ((w p)⁻¹ * (w p * h)) else 0)‖ ^ 2) := by
        congr 1; ext p
        exact (tsum_trans (w p)
          (fun u => ENNReal.ofReal (‖(if K p u then f ((w p)⁻¹ * u) else 0)‖ ^ 2))).symm
    _ = ∑' h, ∑ p, ENNReal.ofReal
          (‖(if K p (w p * h) then f ((w p)⁻¹ * (w p * h)) else 0)‖ ^ 2) :=
        (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ ≤ ∑' h, ENNReal.ofReal (‖f h‖ ^ 2) := by
        apply ENNReal.tsum_le_tsum; intro h
        have : ∀ p, ENNReal.ofReal
            (‖(if K p (w p * h) then f ((w p)⁻¹ * (w p * h)) else 0)‖ ^ 2) =
            if K p (w p * h) then ENNReal.ofReal (‖f h‖ ^ 2) else 0 := by
          intro p; split_ifs <;> simp
        simp_rw [this]
        exact count_le _ _ (fun p _ q _ hp hq => hK h p q hp hq) _

lemma part11 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → ℂ) (w : ι₁ → ι₂ → Γ)
    (f : Γ → ℂ) (K : ι₁ → ι₂ → Γ → Prop) [∀ x y u, Decidable (K x y u)]
    (hK : ∀ h x y x' y', K x y (w x y * h) → K x' y' (w x' y' * h) → x = x' ∧ y = y') :
    En (fun u => ∑ x, ∑ y, if K x y u then c x y * f ((w x y)⁻¹ * u) else 0) ≤
      ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have key : ∀ u, ‖∑ x, ∑ y, (if K x y u then c x y * f ((w x y)⁻¹ * u) else 0)‖ ^ 2 ≤
      ∑ p : ι₁ × ι₂, (∑ x, ∑ y, ‖c x y‖ ^ 2) *
        ‖(fun (p : ι₁ × ι₂) u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p u‖ ^ 2 := by
    intro u
    have hs : (∑ x, ∑ y, (if K x y u then c x y * f ((w x y)⁻¹ * u) else 0)) =
        ∑ p : ι₁ × ι₂, c p.1 p.2 *
          (fun (p : ι₁ × ι₂) u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p u := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have hc : (∑ x, ∑ y, ‖c x y‖ ^ 2) = ∑ p : ι₁ × ι₂, ‖c p.1 p.2‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]
    rw [hs, ← Finset.mul_sum, hc]
    exact cs_sum _ _ _
  calc _ ≤ ∑ p : ι₁ × ι₂, ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) *
        En ((fun (p : ι₁ × ι₂) u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p) :=
        En_le_sum _ _ _ (fun p => by positivity) _ key
    _ = ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) *
        ∑ p : ι₁ × ι₂, En (fun u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        have hK' : ∀ (h : Γ) (p q : ι₁ × ι₂), K p.1 p.2 (w p.1 p.2 * h) →
            K q.1 q.2 (w q.1 q.2 * h) → p = q := by
          intro h p q hp hq
          obtain ⟨h1, h2⟩ := hK h p.1 p.2 q.1 q.2 hp hq
          exact Prod.ext h1 h2
        have T := trans_count (ι := ι₁ × ι₂) (fun p => w p.1 p.2) f (fun p u => K p.1 p.2 u) hK'
        gcongr

lemma partMixed {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → ℂ)
    (w : ι₁ → ι₂ → Γ) (f : Γ → ℂ) (I : ι₁ → Γ → Prop) (J : ι₁ → ι₂ → Γ → Prop)
    [∀ x u, Decidable (I x u)] [∀ x y u, Decidable (J x y u)]
    (hI : ∀ u x x', I x u → I x' u → x = x')
    (hJ : ∀ h x y y', J x y (w x y * h) → J x y' (w x y' * h) → y = y') :
    En (fun u => ∑ x, ∑ y, if I x u ∧ J x y u then c x y * f ((w x y)⁻¹ * u) else 0) ≤
      ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have key : ∀ u, ‖∑ x, ∑ y, (if I x u ∧ J x y u then c x y * f ((w x y)⁻¹ * u) else 0)‖ ^ 2 ≤
      ∑ p : ι₁ × ι₂, (∑ y', ‖c p.1 y'‖ ^ 2) *
        ‖(fun (p : ι₁ × ι₂) u => if J p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p u‖ ^ 2 := by
    intro u
    have e1 : ∀ x, (∑ y, if I x u ∧ J x y u then c x y * f ((w x y)⁻¹ * u) else 0) =
        if I x u then ∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0) else 0 := by
      intro x
      by_cases hx : I x u
      · rw [if_pos hx]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hx, true_and]
        split_ifs <;> simp
      · rw [if_neg hx]
        exact Finset.sum_eq_zero fun y _ => by simp [hx]
    simp_rw [e1]
    calc ‖∑ x, if I x u then ∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0) else 0‖ ^ 2
        ≤ ∑ x, ‖if I x u then ∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0)
            else 0‖ ^ 2 := by
          apply uniq_sum; intro x _ x' _ h1 h2
          have k1 : I x u := by by_contra hk; simp [hk] at h1
          have k2 : I x' u := by by_contra hk; simp [hk] at h2
          exact hI u x x' k1 k2
      _ ≤ ∑ x, ‖∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0)‖ ^ 2 := by
          apply Finset.sum_le_sum; intro x _; split_ifs
          · exact le_rfl
          · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            positivity
      _ ≤ ∑ x, (∑ y, ‖c x y‖ ^ 2) * ∑ y, ‖(if J x y u then f ((w x y)⁻¹ * u) else 0)‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => cs_sum _ _ _
      _ = _ := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
  calc _ ≤ ∑ p : ι₁ × ι₂, ENNReal.ofReal (∑ y', ‖c p.1 y'‖ ^ 2) *
        En ((fun (p : ι₁ × ι₂) u => if J p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p) :=
        En_le_sum _ _ _ (fun p => by positivity) _ key
    _ = ∑ x, ENNReal.ofReal (∑ y', ‖c x y'‖ ^ 2) *
        ∑ y, En (fun u => if J x y u then f ((w x y)⁻¹ * u) else 0) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
    _ ≤ ∑ x, ENNReal.ofReal (∑ y', ‖c x y'‖ ^ 2) * En f := by
        gcongr with x
        exact trans_count (fun y => w x y) f (fun y u => J x y u)
          (fun h y y' hy hy' => hJ h x y y' hy hy')
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]

end Parts

section HG
open Classical

variable {Γ : Type*} [Group Γ]

/-- a ping-pong system on `Γ` indexed by letters `L` -/
structure PP (Γ L : Type*) [Group Γ] where
  ι : L → L
  e : L → Γ
  C : L → Set Γ
  ιι : ∀ a, ι (ι a) = a
  disj : ∀ {a b : L} {u : Γ}, u ∈ C a → u ∈ C b → a = b
  p2 : ∀ {a : L} {u : Γ}, u ∉ C (ι a) → e a * u ∈ C a
  p3 : ∀ {a : L} {u : Γ}, u ∈ C (ι a) → e a * u ∉ C a

lemma PP.mem_of_not {L : Type*} (P : PP Γ L) {a : L} {u : Γ} (h : P.e a * u ∉ P.C a) :
    u ∈ P.C (P.ι a) := by
  by_contra hu; exact h (P.p2 hu)

lemma PP.ι_inj {L : Type*} (P : PP Γ L) {a b : L} (h : P.ι a = P.ι b) : a = b := by
  rw [← P.ιι a, h, P.ιι]

lemma En_split3 (T A B D : Γ → ℂ) (h : ∀ u, T u = A u + B u + D u) :
    En T ≤ 3 * (En A + En B + En D) := by
  unfold En
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro u
  rw [h u]
  calc ENNReal.ofReal (‖A u + B u + D u‖ ^ 2)
      ≤ ENNReal.ofReal (3 * (‖A u‖ ^ 2 + ‖B u‖ ^ 2 + ‖D u‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (sq3 _ _ _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp

lemma En_split4 (T A B D E : Γ → ℂ) (h : ∀ u, T u = A u + B u + D u + E u) :
    En T ≤ 4 * (En A + En B + En D + En E) := by
  unfold En
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro u
  rw [h u]
  calc ENNReal.ofReal (‖A u + B u + D u + E u‖ ^ 2)
      ≤ ENNReal.ofReal (4 * (‖A u‖ ^ 2 + ‖B u‖ ^ 2 + ‖D u‖ ^ 2 + ‖E u‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (sq4 _ _ _ _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp

theorem hg2 {L : Type*} [Fintype L] (P : PP Γ L) (c : L → L → ℂ) (hc : ∀ x, c x (P.ι x) = 0)
    (f : Γ → ℂ) :
    En (fun u => ∑ x, ∑ y, c x y * f ((P.e x * P.e y)⁻¹ * u)) ≤
      9 * ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have e1 : ∀ x y (h : Γ), (P.e x)⁻¹ * (P.e x * P.e y * h) = P.e y * h := by
    intro x y h; rw [mul_assoc, inv_mul_cancel_left]
  have U0 : ∀ u x y x' y', ((P.e x)⁻¹ * u ∈ P.C y ∧ y ≠ P.ι x) →
      ((P.e x')⁻¹ * u ∈ P.C y' ∧ y' ≠ P.ι x') → x = x' ∧ y = y' := by
    rintro u x y x' y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hx : u ∈ P.C x := by
      have : (P.e x)⁻¹ * u ∉ P.C (P.ι x) := fun h => h2 (P.disj h1 h)
      simpa using P.p2 this
    have hx' : u ∈ P.C x' := by
      have : (P.e x')⁻¹ * u ∉ P.C (P.ι x') := fun h => h2' (P.disj h1' h)
      simpa using P.p2 this
    obtain rfl := P.disj hx hx'
    exact ⟨rfl, P.disj h1 h1'⟩
  have U1J : ∀ (h : Γ) x y y', (P.e x)⁻¹ * (P.e x * P.e y * h) ∉ P.C y →
      (P.e x)⁻¹ * (P.e x * P.e y' * h) ∉ P.C y' → y = y' := by
    intro h x y y' h1 h2
    rw [e1] at h1 h2
    exact P.ι_inj (P.disj (P.mem_of_not h1) (P.mem_of_not h2))
  have U2 : ∀ (h : Γ) x y x' y',
      ((P.e x)⁻¹ * (P.e x * P.e y * h) ∉ P.C y ∧ P.e x * P.e y * h ∉ P.C x) →
      ((P.e x')⁻¹ * (P.e x' * P.e y' * h) ∉ P.C y' ∧ P.e x' * P.e y' * h ∉ P.C x') →
      x = x' ∧ y = y' := by
    rintro h x y x' y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    rw [e1] at h1 h1'
    obtain rfl := P.ι_inj (P.disj (P.mem_of_not h1) (P.mem_of_not h1'))
    rw [mul_assoc] at h2 h2'
    exact ⟨P.ι_inj (P.disj (P.mem_of_not h2) (P.mem_of_not h2')), rfl⟩
  have b0 := part00 c (fun x y => P.e x * P.e y) f
    (fun x y u => (P.e x)⁻¹ * u ∈ P.C y ∧ y ≠ P.ι x) U0
  have b1 := partMixed c (fun x y => P.e x * P.e y) f (fun x u => u ∈ P.C x)
    (fun x y u => (P.e x)⁻¹ * u ∉ P.C y) (fun u x x' => P.disj) U1J
  have b2 := part11 c (fun x y => P.e x * P.e y) f
    (fun x y u => (P.e x)⁻¹ * u ∉ P.C y ∧ u ∉ P.C x) U2
  refine (En_split3 _
    (fun u => ∑ x, ∑ y, if (P.e x)⁻¹ * u ∈ P.C y ∧ y ≠ P.ι x then
      c x y * f ((P.e x * P.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∈ P.C x ∧ (P.e x)⁻¹ * u ∉ P.C y then
      c x y * f ((P.e x * P.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if (P.e x)⁻¹ * u ∉ P.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * P.e y)⁻¹ * u) else 0) ?_).trans ?_
  · intro u
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = P.ι x
    · subst hy; simp [hc]
    · by_cases h1 : (P.e x)⁻¹ * u ∈ P.C y
      · simp [h1, hy]
      · by_cases h2 : u ∈ P.C x
        · simp [h1, h2]
        · simp [h1, h2]
  · calc _ ≤ 3 * (ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f) :=
          mul_le_mul' le_rfl (add_le_add (add_le_add b0 b1) b2)
      _ = _ := by ring


theorem hg11 {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂] (P : PP Γ L₁) (Q : PP Γ L₂)
    (comm : ∀ x y, P.e x * Q.e y = Q.e y * P.e x)
    (invP : ∀ x y u, Q.e y * u ∈ P.C x ↔ u ∈ P.C x)
    (invQ : ∀ x y u, P.e x * u ∈ Q.C y ↔ u ∈ Q.C y)
    (c : L₁ → L₂ → ℂ) (f : Γ → ℂ) :
    En (fun u => ∑ x, ∑ y, c x y * f ((P.e x * Q.e y)⁻¹ * u)) ≤
      16 * ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have tP : ∀ x y (h : Γ), P.e x * Q.e y * h ∉ P.C x → h ∈ P.C (P.ι x) := by
    intro x y h hh
    rw [mul_assoc] at hh
    exact (invP _ _ _).1 (P.mem_of_not hh)
  have tQ : ∀ x y (h : Γ), P.e x * Q.e y * h ∉ Q.C y → h ∈ Q.C (Q.ι y) := by
    intro x y h hh
    rw [comm, mul_assoc] at hh
    exact (invQ _ _ _).1 (Q.mem_of_not hh)
  have tP' : ∀ y x (h : Γ), (fun y x => P.e x * Q.e y) y x * h ∉ P.C x →
      h ∈ P.C (P.ι x) := fun y x h hh => tP x y h hh
  have b00 := part00 c (fun x y => P.e x * Q.e y) f (fun x y u => u ∈ P.C x ∧ u ∈ Q.C y)
    (fun u x y x' y' h1 h2 => ⟨P.disj h1.1 h2.1, Q.disj h1.2 h2.2⟩)
  have b11 := part11 c (fun x y => P.e x * Q.e y) f (fun x y u => u ∉ P.C x ∧ u ∉ Q.C y)
    (fun h x y x' y' h1 h2 => ⟨P.ι_inj (P.disj (tP x y h h1.1) (tP x' y' h h2.1)),
      Q.ι_inj (Q.disj (tQ x y h h1.2) (tQ x' y' h h2.2))⟩)
  have b01 := partMixed c (fun x y => P.e x * Q.e y) f (fun x u => u ∈ P.C x)
    (fun x y u => u ∉ Q.C y) (fun u x x' => P.disj)
    (fun h x y y' h1 h2 => Q.ι_inj (Q.disj (tQ x y h h1) (tQ x y' h h2)))
  have b10 := partMixed (fun y x => c x y) (fun y x => P.e x * Q.e y) f (fun y u => u ∈ Q.C y)
    (fun y x u => u ∉ P.C x) (fun u y y' => Q.disj)
    (fun h y x x' h1 h2 => P.ι_inj (P.disj (tP' y x h h1) (tP' y x' h h2)))
  have hcs : (∑ y, ∑ x, ‖c x y‖ ^ 2) = ∑ x, ∑ y, ‖c x y‖ ^ 2 := Finset.sum_comm
  rw [hcs] at b10
  have hfun : (fun u => ∑ y, ∑ x, if u ∈ Q.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0) =
      (fun u => ∑ x, ∑ y, if u ∈ Q.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0) := by
    funext u; exact Finset.sum_comm
  rw [hfun] at b10
  refine (En_split4 _
    (fun u => ∑ x, ∑ y, if u ∈ P.C x ∧ u ∈ Q.C y then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∉ P.C x ∧ u ∉ Q.C y then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∈ P.C x ∧ u ∉ Q.C y then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∈ Q.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0) ?_).trans ?_
  · intro u
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : u ∈ P.C x <;> by_cases h2 : u ∈ Q.C y <;> simp [h1, h2]
  · calc _ ≤ 4 * (ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f) :=
          mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add b00 b11) b01) b10)
      _ = _ := by ring

end HG

section Concrete

variable {r d : ℕ}

def ej (j : Fin r) (a : Ltr d) : G r d := Pi.mulSingle j (ltr a)

lemma ej_mul_apply_same (j : Fin r) (a : Ltr d) (u : G r d) : (ej j a * u) j = ltr a * u j := by
  simp [ej]

lemma ej_mul_apply_ne {i j : Fin r} (h : i ≠ j) (a : Ltr d) (u : G r d) : (ej j a * u) i = u i := by
  simp [ej, Pi.mulSingle_eq_of_ne h]

lemma ej_iv (j : Fin r) (a : Ltr d) : ej j (iv a) = (ej j a)⁻¹ := by
  simp [ej, ltr_iv, Pi.mulSingle_inv]

lemma ej_comm {j l : Fin r} (h : j ≠ l) (a b : Ltr d) : ej j a * ej l b = ej l b * ej j a := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [ej, Pi.mulSingle_eq_of_ne h]
  · by_cases hil : i = l
    · subst hil; simp [ej, Pi.mulSingle_eq_of_ne hij]
    · simp [ej, Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne hil]

lemma branch_eq (b : Branch r d) : branch b = ej b.1 b.2 := by
  obtain ⟨j, i, e⟩ := b
  cases e
  · simp only [branch, gen, ej, ltr, Bool.false_eq_true, if_false]
    rw [← Pi.mulSingle_inv]
    congr 1
  · simp only [branch, gen, ej, ltr, if_true]
    rfl

/-- the ping-pong system of the `j`-th factor -/
def ppj (r d : ℕ) (j : Fin r) : PP (G r d) (Ltr d) where
  ι := iv
  e := ej j
  C := fun a => {u | u j ∈ cone a}
  ιι := iv_iv
  disj := fun {_ _ _} h1 h2 => cone_disj h1 h2
  p2 := fun {a u} h => by
    show (ej j a * u) j ∈ cone a
    rw [ej_mul_apply_same]; exact pp2 h
  p3 := fun {a u} h => by
    show (ej j a * u) j ∉ cone a
    rw [ej_mul_apply_same]; exact pp3 h

lemma leftReg_apply {Γ : Type*} [Group Γ] (g : Γ) (f : L2 Γ) (u : Γ) :
    (leftReg g f) u = f (g⁻¹ * u) := rfl

lemma eval_sum {Γ : Type*} [Group Γ] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : ι₁ → ι₂ → ℂ) (w : ι₁ → ι₂ → Γ) (f : L2 Γ) (u : Γ) :
    ((∑ x, ∑ y, c x y • leftReg (w x y)) f) u = ∑ x, ∑ y, c x y * f ((w x y)⁻¹ * u) := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftReg_apply]

lemma En_lp {Γ : Type*} (f : L2 Γ) : En (fun u => f u) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp f
  have hs := (lp.memℓp f).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hs
  unfold En
  rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun u => by positivity) hs]

lemma opnorm_le_of_En {Γ : Type*} [Group Γ] (T : L2 Γ →L[ℂ] L2 Γ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ f : L2 Γ, En (fun u => T f u) ≤ ENNReal.ofReal (B ^ 2) * En (fun u => f u)) :
    ‖T‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound T hB (fun f => ?_)
  have h1 := h f
  rw [En_lp, En_lp, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : ‖T f‖ ^ 2 ≤ (B * ‖f‖) ^ 2 := by rw [mul_pow]; exact h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

theorem sector_same (j : Fin r) (c : Ltr d → Ltr d → ℂ) (hc : ∀ x, c x (iv x) = 0) :
    ‖∑ x, ∑ y, c x y • leftReg (ej j x * ej j y)‖ ≤
      3 * Real.sqrt (∑ x, ∑ y, ‖c x y‖ ^ 2) := by
  apply opnorm_le_of_En _ _ (by positivity)
  intro f
  have h := hg2 (ppj r d j) c hc (fun u => f u)
  have e1 : (fun u => ((∑ x, ∑ y, c x y • leftReg (ej j x * ej j y)) f) u) =
      (fun u => ∑ x, ∑ y, c x y * f (((ppj r d j).e x * (ppj r d j).e y)⁻¹ * u)) := by
    funext u; rw [eval_sum]; rfl
  rw [e1]
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem sector_mixed {j l : Fin r} (hjl : j ≠ l) (c : Ltr d → Ltr d → ℂ) :
    ‖∑ x, ∑ y, c x y • leftReg (ej j x * ej l y)‖ ≤
      4 * Real.sqrt (∑ x, ∑ y, ‖c x y‖ ^ 2) := by
  apply opnorm_le_of_En _ _ (by positivity)
  intro f
  have h := hg11 (ppj r d j) (ppj r d l) (fun x y => ej_comm hjl x y)
    (fun x y u => by
      show (ej l y * u) j ∈ cone x ↔ u j ∈ cone x
      rw [ej_mul_apply_ne hjl])
    (fun x y u => by
      show (ej j x * u) l ∈ cone y ↔ u l ∈ cone y
      rw [ej_mul_apply_ne (Ne.symm hjl)])
    c (fun u => f u)
  have e1 : (fun u => ((∑ x, ∑ y, c x y • leftReg (ej j x * ej l y)) f) u) =
      (fun u => ∑ x, ∑ y, c x y * f (((ppj r d j).e x * (ppj r d l).e y)⁻¹ * u)) := by
    funext u; rw [eval_sum]; rfl
  rw [e1]
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num


lemma ltr_injective : Function.Injective (ltr (d := d)) := by
  intro a b h
  have h2 := congrArg FreeGroup.toWord h
  simp only [ltr, FreeGroup.toWord_mk, FreeGroup.reduce_singleton, List.cons.injEq,
    and_true] at h2
  exact h2

lemma ltr_ne_one (a : Ltr d) : ltr a ≠ 1 := by
  intro h
  have h2 := congrArg FreeGroup.toWord h
  simp [ltr, FreeGroup.toWord_mk] at h2

lemma branch_injective : Function.Injective (branch (r := r) (d := d)) := by
  intro b b' h
  rw [branch_eq, branch_eq] at h
  obtain ⟨j, a⟩ := b
  obtain ⟨l, a'⟩ := b'
  simp only at h
  by_cases hjl : j = l
  · subst hjl
    have := congrFun h j
    simp only [ej, Pi.mulSingle_eq_same] at this
    rw [ltr_injective this]
  · exfalso
    have := congrFun h j
    simp only [ej, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hjl] at this
    exact ltr_ne_one a this

/-- branch labels as elements of `S r d` -/
def bS (b : Branch r d) : S r d := ⟨branch b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩

lemma bS_bijective : Function.Bijective (bS (r := r) (d := d)) := by
  constructor
  · intro b b' h
    exact branch_injective (congrArg Subtype.val h)
  · rintro ⟨g, hg⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨b, rfl⟩

lemma bS_val (b : Branch r d) : ((bS b : S r d) : G r d) = ej b.1 b.2 := branch_eq b

lemma reindex {M : Type*} [AddCommMonoid M] (Φ : S r d → S r d → M) :
    ∑ s, ∑ t, Φ s t = ∑ j, ∑ l, ∑ x, ∑ y, Φ (bS (j, iv x)) (bS (l, y)) := by
  have hb := bS_bijective (r := r) (d := d)
  calc ∑ s, ∑ t, Φ s t = ∑ b, ∑ t, Φ (bS b) t := (hb.sum_comp (fun s => ∑ t, Φ s t)).symm
    _ = ∑ b, ∑ b', Φ (bS b) (bS b') := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact (hb.sum_comp (fun t => Φ (bS b) t)).symm
    _ = ∑ j, ∑ a, ∑ l, ∑ a', Φ (bS (j, a)) (bS (l, a')) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ j, ∑ x, ∑ l, ∑ y, Φ (bS (j, iv x)) (bS (l, y)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (Function.Involutive.toPerm iv iv_iv)
          (fun a => ∑ l, ∑ a', Φ (bS (j, a)) (bS (l, a')))).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_comm

lemma reindex_diag {M : Type*} [AddCommMonoid M] (Φ : S r d → M) :
    ∑ s, Φ s = ∑ j, ∑ x, Φ (bS (j, iv x)) := by
  have hb := bS_bijective (r := r) (d := d)
  rw [← hb.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Equiv.sum_comp (Function.Involutive.toPerm iv iv_iv) (fun a => Φ (bS (j, a)))).symm

lemma sum_sum_ite_and {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (a : α) (b : β) (F : α → β → M) :
    ∑ l, ∑ y, (if a = l ∧ y = b then F l y else 0) = F a b := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']


theorem Q_bound (A : Matrix (S r d) (S r d) ℂ) (hA : Admissible A) :
    ‖∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d))‖ ≤
      Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) := by
  obtain ⟨-, htr, hhs⟩ := hA
  set A'' : Fin r → Fin r → Ltr d → Ltr d → ℂ := fun j l x y => A (bS (j, iv x)) (bS (l, y))
    with hA''
  set c : Fin r → Fin r → Ltr d → Ltr d → ℂ :=
    fun j l x y => if j = l ∧ y = iv x then 0 else A'' j l x y with hc
  have hval : ∀ j l x y, ((bS (j, iv x) : S r d) : G r d)⁻¹ * ((bS (l, y) : S r d) : G r d) =
      ej j x * ej l y := by
    intro j l x y
    rw [bS_val, bS_val, ej_iv, inv_inv]
  -- the trace in branch coordinates
  have htr' : ∑ j, ∑ x, A'' j j x (iv x) = 0 := by
    have := reindex_diag (r := r) (d := d) (fun s => A s s)
    rw [← this]
    exact htr
  have hQ : ∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d)) =
      ∑ j, ∑ l, ∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y) := by
    rw [reindex (fun s t => A s t • leftReg (((s : G r d))⁻¹ * (t : G r d)))]
    simp_rw [hval]
    have hsplit : ∀ j l x y, A'' j l x y • leftReg (ej j x * ej l y) =
        c j l x y • leftReg (ej j x * ej l y) +
        (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) := by
      intro j l x y
      simp only [hc]
      split_ifs <;> simp
    have hdiag : ∑ j, ∑ l, ∑ x, ∑ y,
        (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) =
        (0 : L2 (G r d) →L[ℂ] L2 (G r d)) := by
      have h1 : ∀ j x, ∑ l, ∑ y,
          (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) =
          A'' j j x (iv x) • leftReg (1 : G r d) := by
        intro j x
        have := sum_sum_ite_and j (iv x)
          (fun l y => A'' j l x y • leftReg (ej j x * ej l y))
        rw [ej_iv, mul_inv_cancel] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      calc _ = ∑ j, ∑ x, ∑ l, ∑ y,
            (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, ∑ x, A'' j j x (iv x) • leftReg (1 : G r d) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => h1 j x
        _ = (∑ j, ∑ x, A'' j j x (iv x)) • leftReg (1 : G r d) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_smul]
        _ = 0 := by rw [htr', zero_smul]
    calc ∑ j, ∑ l, ∑ x, ∑ y, A'' j l x y • leftReg (ej j x * ej l y)
        = ∑ j, ∑ l, ∑ x, ∑ y, (c j l x y • leftReg (ej j x * ej l y) +
          (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y)) := by
          simp_rw [← hsplit]
      _ = _ := by
          simp only [Finset.sum_add_distrib, hdiag, add_zero]
  rw [hQ]
  have hsec : ∀ j l, ‖∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y)‖ ≤
      (if j = l then (3:ℝ) else 4) * Real.sqrt (∑ x, ∑ y, ‖c j l x y‖ ^ 2) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl]
      exact sector_same j (c j j) (fun x => by simp [hc])
    · rw [if_neg hjl]
      exact sector_mixed hjl (c j l)
  set N : Fin r → Fin r → ℝ := fun j l => ∑ x, ∑ y, ‖c j l x y‖ ^ 2 with hN
  set B : Fin r → Fin r → ℝ := fun j l => if j = l then 3 else 4 with hB
  have hN0 : ∀ j l, 0 ≤ N j l := fun j l => by simp only [hN]; positivity
  have hNsum : ∑ j, ∑ l, N j l ≤ 1 := by
    have h1 : ∀ j l, N j l ≤ ∑ x, ∑ y, ‖A'' j l x y‖ ^ 2 := by
      intro j l
      simp only [hN]
      apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
      simp only [hc]; split_ifs
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · exact le_rfl
    have h2 : ∑ j, ∑ l, ∑ x, ∑ y, ‖A'' j l x y‖ ^ 2 = 1 := by
      have := reindex (r := r) (d := d) (fun s t => ‖A s t‖ ^ 2)
      rw [← this]
      have h3 : hsNorm A = 1 := hhs
      unfold hsNorm at h3
      rwa [Real.sqrt_eq_one] at h3
    calc ∑ j, ∑ l, N j l ≤ ∑ j, ∑ l, ∑ x, ∑ y, ‖A'' j l x y‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => h1 j l
      _ = 1 := h2
  have hBsum : ∑ j, ∑ l, B j l ^ 2 = 16 * (r : ℝ) ^ 2 - 7 * r := by
    have : ∀ j l, B j l ^ 2 = 16 - 7 * (if j = l then 1 else 0) := by
      intro j l; simp only [hB]; split_ifs <;> norm_num
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  calc ‖∑ j, ∑ l, ∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y)‖
      ≤ ∑ j, ∑ l, ‖∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j, ∑ l, B j l * Real.sqrt (N j l) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hsec j l
    _ ≤ Real.sqrt (∑ j, ∑ l, B j l ^ 2) * Real.sqrt (∑ j, ∑ l, N j l) := by
        rw [← Real.sqrt_mul (by positivity)]
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
          (fun p => B p.1 p.2) (fun p => Real.sqrt (N p.1 p.2))
        simp only [Fintype.sum_prod_type] at this
        have hsq : ∀ j l, Real.sqrt (N j l) ^ 2 = N j l := fun j l => Real.sq_sqrt (hN0 j l)
        simp_rw [hsq] at this
        exact (le_abs_self _).trans (Real.abs_le_sqrt this)
    _ ≤ Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) * Real.sqrt 1 := by
        rw [hBsum]; gcongr
    _ = _ := by rw [Real.sqrt_one, mul_one]

end Concrete

end P51

namespace P52
open P51
open Classical

variable {d : ℕ}

lemma norm_eq_length (g : FreeGroup (Fin d)) : g.norm = g.toWord.length := rfl

lemma ballSet_finite (d n : ℕ) : {g : FreeGroup (Fin d) | g.norm ≤ n}.Finite :=
  (List.finite_length_le (Ltr d) n).preimage FreeGroup.toWord_injective.injOn

noncomputable def ball (d n : ℕ) : Finset (FreeGroup (Fin d)) := (ballSet_finite d n).toFinset

lemma mem_ball {n : ℕ} {g : FreeGroup (Fin d)} : g ∈ ball d n ↔ g.norm ≤ n := by
  simp [ball]

noncomputable def sphere (d q : ℕ) : Finset (FreeGroup (Fin d)) :=
  (ball d q).filter (fun g => g.norm = q)

lemma mem_sphere {q : ℕ} {g : FreeGroup (Fin d)} : g ∈ sphere d q ↔ g.norm = q := by
  simp only [sphere, Finset.mem_filter, mem_ball]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.le, h⟩

lemma norm_ltr_mul_of_not {a : Ltr d} {g : FreeGroup (Fin d)} (h : g ∉ cone (iv a)) :
    (ltr a * g).norm = g.norm + 1 := by
  rw [norm_eq_length, toWord_ltr_mul_of_not h, norm_eq_length]; rfl

lemma norm_ltr_mul_of_mem {a : Ltr d} {g : FreeGroup (Fin d)} (h : g ∈ cone (iv a)) :
    (ltr a * g).norm + 1 = g.norm := by
  simp only [cone, Set.mem_setOf_eq] at h
  rcases hw : g.toWord with _ | ⟨hd, tl⟩
  · rw [hw] at h; simp at h
  · rw [hw] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [norm_eq_length, toWord_ltr_mul_of_eq hw, norm_eq_length, hw]
    rfl

lemma one_not_mem_cone (a : Ltr d) : (1 : FreeGroup (Fin d)) ∉ cone a := by
  simp [cone, FreeGroup.toWord_one]

lemma card_cone_filter (g : FreeGroup (Fin d)) :
    (Finset.univ.filter (fun a : Ltr d => g ∈ cone (iv a))).card = if g = 1 then 0 else 1 := by
  split_ifs with hg
  · subst hg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _; exact one_not_mem_cone _
  · rcases hw : g.toWord with _ | ⟨hd, tl⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.mp hw) hg
    · rw [Finset.card_eq_one]
      refine ⟨iv hd, ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cone,
        Set.mem_setOf_eq, hw, List.head?_cons, Option.some.injEq]
      constructor
      · intro h; rw [h, iv_iv]
      · intro h; rw [h, iv_iv]

lemma card_univ_ltr : (Finset.univ : Finset (Ltr d)).card = 2 * d := by
  simp [Finset.card_univ, Fintype.card_prod, mul_comm]

lemma card_not_cone_filter (g : FreeGroup (Fin d)) :
    ((Finset.univ.filter (fun a : Ltr d => g ∉ cone (iv a))).card : ℝ) =
      if g = 1 then 2 * (d : ℝ) else 2 * (d : ℝ) - 1 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Ltr d))) (fun a => g ∈ cone (iv a))
  rw [card_univ_ltr, card_cone_filter] at h
  split_ifs at h ⊢ with hg
  · have : ((Finset.univ.filter (fun a : Ltr d => g ∉ cone (iv a))).card) = 2 * d := by omega
    rw [this]; push_cast; rfl
  · have : ((Finset.univ.filter (fun a : Ltr d => g ∉ cone (iv a))).card) + 1 = 2 * d := by omega
    have h2 : ((Finset.univ.filter (fun a : Ltr d => g ∉ cone (iv a))).card : ℝ) + 1 = 2 * d := by
      exact_mod_cast this
    linarith


lemma card_T (q : ℕ) :
    ((sphere d q ×ˢ Finset.univ).filter
      (fun p : FreeGroup (Fin d) × Ltr d => p.1 ∉ cone (iv p.2))).card =
      ∑ g ∈ sphere d q, (Finset.univ.filter (fun a : Ltr d => g ∉ cone (iv a))).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.card_filter]

lemma card_sphere_succ' (q : ℕ) :
    (sphere d (q + 1)).card = ((sphere d q ×ˢ Finset.univ).filter
      (fun p : FreeGroup (Fin d) × Ltr d => p.1 ∉ cone (iv p.2))).card := by
  symm
  apply Finset.card_bij (fun p _ => ltr p.2 * p.1)
  · rintro ⟨g, a⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_sphere, Finset.mem_univ,
      and_true] at hp
    rw [mem_sphere, norm_ltr_mul_of_not hp.2, hp.1]
  · rintro ⟨g, a⟩ hp ⟨g', a'⟩ hp' h
    simp only [Finset.mem_filter, Finset.mem_product, mem_sphere, Finset.mem_univ,
      and_true] at hp hp'
    simp only at h
    have h1 := pp2 hp.2
    have h2 := pp2 hp'.2
    rw [h] at h1
    obtain rfl := cone_disj h1 h2
    obtain rfl := mul_left_cancel h
    rfl
  · intro h hh
    rw [mem_sphere] at hh
    rcases hw : h.toWord with _ | ⟨a, tl⟩
    · rw [norm_eq_length, hw] at hh; simp at hh
    · have hw' : h.toWord = iv (iv a) :: tl := by rw [iv_iv]; exact hw
      have e := toWord_ltr_mul_of_eq hw'
      refine ⟨(ltr (iv a) * h, a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, mem_sphere, Finset.mem_univ, and_true]
        constructor
        · rw [norm_eq_length, e]
          rw [norm_eq_length, hw] at hh
          simpa using hh
        · simp only [cone, Set.mem_setOf_eq, e]
          have hr := FreeGroup.isReduced_toWord (x := h)
          rw [hw] at hr
          rcases tl with _ | ⟨b, tl'⟩
          · simp
          · simp only [List.head?_cons, Option.some.injEq]
            rintro rfl
            rw [FreeGroup.isReduced_cons_cons] at hr
            have := hr.1 rfl
            simp [iv] at this
      · simp only
        rw [ltr_iv, mul_inv_cancel_left]

lemma sphere_zero : sphere d 0 = {1} := by
  ext g
  rw [mem_sphere, Finset.mem_singleton, FreeGroup.norm_eq_zero]

lemma card_sphere (q : ℕ) :
    ((sphere d (q + 1)).card : ℝ) = 2 * d * (2 * (d : ℝ) - 1) ^ q := by
  induction q with
  | zero =>
    rw [card_sphere_succ', card_T, sphere_zero, Finset.sum_singleton]
    have := card_not_cone_filter (d := d) 1
    rw [if_pos rfl] at this
    rw [this]; ring
  | succ q ih =>
    rw [card_sphere_succ', card_T]
    push_cast
    rw [Finset.sum_congr rfl (fun g hg => by
      rw [card_not_cone_filter, if_neg (by
        rw [mem_sphere] at hg
        intro h1; rw [h1, FreeGroup.norm_one] at hg; omega)])]
    rw [Finset.sum_const, nsmul_eq_mul, ih]
    ring

lemma radial_sum (φ : ℕ → ℝ) (M : ℕ) (hφ : ∀ q, M < q → φ q = 0) :
    ∑' g : FreeGroup (Fin d), φ g.norm =
      ∑ q ∈ Finset.range (M + 1), ((sphere d q).card : ℝ) * φ q := by
  rw [tsum_eq_sum (s := ball d M) (fun g hg => hφ _ (by rw [mem_ball] at hg; omega))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := FreeGroup.norm) (t := Finset.range (M + 1))
    (fun g hg => by rw [mem_ball] at hg; rw [Finset.mem_range]; omega)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have : (ball d M).filter (fun g => g.norm = q) = sphere d q := by
    ext g
    simp only [Finset.mem_filter, mem_ball, mem_sphere]
    rw [Finset.mem_range] at hq
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [this, Finset.sum_congr rfl (fun g hg => by rw [mem_sphere.mp hg]), Finset.sum_const,
    nsmul_eq_mul]

/-- the radial profile of `Lf` for a radial `f = φ ∘ |·|` -/
def Lψ (d : ℕ) (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * d * φ 1
  | (q + 1) => (2 * d - 1) * φ (q + 2) + φ q

lemma L_radial (φ : ℕ → ℝ) (g : FreeGroup (Fin d)) :
    ∑ a : Ltr d, φ (ltr a * g).norm = Lψ d φ g.norm := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => g ∈ cone (iv a))]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a : Ltr d => g ∈ cone (iv a)), φ (ltr a * g).norm =
      ((Finset.univ.filter (fun a : Ltr d => g ∈ cone (iv a))).card : ℝ) * φ (g.norm - 1) := by
    rw [Finset.sum_congr rfl (fun a ha => by
      have := norm_ltr_mul_of_mem (Finset.mem_filter.mp ha).2
      rw [show (ltr a * g).norm = g.norm - 1 by omega]), Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ Finset.univ.filter (fun a : Ltr d => ¬ g ∈ cone (iv a)), φ (ltr a * g).norm =
      ((Finset.univ.filter (fun a : Ltr d => g ∉ cone (iv a))).card : ℝ) * φ (g.norm + 1) := by
    rw [Finset.sum_congr rfl (fun a ha => by
      rw [norm_ltr_mul_of_not (Finset.mem_filter.mp ha).2]), Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, card_cone_filter, card_not_cone_filter]
  by_cases hg : g = 1
  · subst hg; simp [Lψ, FreeGroup.norm_one]
  · rcases hq : g.norm with _ | q
    · exact absurd (FreeGroup.norm_eq_zero.mp hq) hg
    · simp only [hg, if_false, Nat.cast_one, one_mul, Lψ]
      rw [show q + 1 - 1 = q by omega]
      ring


lemma Lψ_zero (φ : ℕ → ℝ) : Lψ d φ 0 = 2 * d * φ 1 := rfl
lemma Lψ_succ (φ : ℕ → ℝ) (q : ℕ) : Lψ d φ (q + 1) = (2 * d - 1) * φ (q + 2) + φ q := rfl

noncomputable def tt (d : ℕ) : ℝ := Real.sqrt (2 * d - 1)

lemma tt_pos (hd : 1 ≤ d) : 0 < tt d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.mpr (by linarith)

lemma tt_sq (hd : 1 ≤ d) : tt d ^ 2 = 2 * d - 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sq_sqrt (by linarith)

/-- the radial profile of the Kesten test function -/
noncomputable def φn (d n q : ℕ) : ℝ := if 1 ≤ q ∧ q ≤ n then ((tt d) ^ q)⁻¹ else 0

lemma φn_zero (n : ℕ) : φn d n 0 = 0 := by simp [φn]

lemma φn_gt {n q : ℕ} (h : n < q) : φn d n q = 0 := by
  simp only [φn]; rw [if_neg]; omega

lemma φn_mem {n q : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ n) : φn d n q = ((tt d) ^ q)⁻¹ := by
  simp only [φn]; rw [if_pos ⟨h1, h2⟩]

lemma φn_nonneg (n q : ℕ) : 0 ≤ φn d n q := by
  simp only [φn]; split_ifs
  · exact inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)
  · exact le_rfl

lemma Lψ_φn_gt {n q : ℕ} (h : n + 1 < q) : Lψ d (φn d n) q = 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Lψ_succ, φn_gt (by omega), φn_gt (by omega)]; ring

lemma S0_eq (hd : 1 ≤ d) (n : ℕ) :
    ∑' g : FreeGroup (Fin d), (φn d n g.norm) ^ 2 = n * (2 * d) / (tt d) ^ 2 := by
  have ht := tt_pos hd
  rw [radial_sum (fun q => (φn d n q) ^ 2) n (fun q hq => by simp [φn_gt hq])]
  rw [Finset.sum_range_succ', φn_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [card_sphere, φn_mem (by omega) (by have := Finset.mem_range.mp hi; omega), ← tt_sq hd])]
  have : ∀ i : ℕ, 2 * (d : ℝ) * (tt d ^ 2) ^ i * ((tt d ^ (i + 1))⁻¹) ^ 2 =
      2 * d / tt d ^ 2 := by
    intro i; field_simp; ring
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma S1_eq (hd : 1 ≤ d) (m : ℕ) :
    ∑' g : FreeGroup (Fin d), φn d (m + 2) g.norm * Lψ d (φn d (m + 2)) g.norm =
      2 * (2 * d) * (m + 1) / tt d := by
  have ht := tt_pos hd
  have hsq := tt_sq hd
  rw [radial_sum (fun q => φn d (m + 2) q * Lψ d (φn d (m + 2)) q) (m + 3)
    (fun q hq => by simp [φn_gt (show m + 2 < q by omega)])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ']
  rw [φn_gt (show m + 2 < m + 3 by omega), φn_zero]
  -- the q = m+2 term
  have e1 : ((sphere d (m + 2)).card : ℝ) * (φn d (m + 2) (m + 2) * Lψ d (φn d (m + 2)) (m + 2)) =
      2 * d / tt d := by
    rw [show m + 2 = (m + 1) + 1 from rfl, card_sphere, Lψ_succ, φn_gt (show m + 1 + 1 < m + 1 + 2 by omega),
      φn_mem (by omega) (le_refl _), φn_mem (by omega) (by omega), ← hsq]
    field_simp; ring
  -- the q = 1 term
  have e2 : ((sphere d (0 + 1)).card : ℝ) * (φn d (m + 2) (0 + 1) * Lψ d (φn d (m + 2)) (0 + 1)) =
      2 * d / tt d := by
    rw [card_sphere, Lψ_succ, φn_zero, φn_mem (by omega) (by omega), φn_mem (by omega) (by omega),
      ← hsq]
    field_simp; ring
  -- middle terms
  have e3 : ∀ j ∈ Finset.range m, ((sphere d (j + 1 + 1)).card : ℝ) *
      (φn d (m + 2) (j + 1 + 1) * Lψ d (φn d (m + 2)) (j + 1 + 1)) = 2 * (2 * d) / tt d := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [card_sphere, Lψ_succ, φn_mem (by omega) (by omega), φn_mem (by omega) (by omega),
      φn_mem (by omega) (by omega), ← hsq]
    field_simp; ring
  rw [e1, e2, Finset.sum_congr rfl e3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [zero_mul, mul_zero, add_zero]
  field_simp
  ring

lemma S2_eq (hd : 1 ≤ d) (m : ℕ) :
    ∑' g : FreeGroup (Fin d), (Lψ d (φn d (m + 2)) g.norm) ^ 2 =
      (2 * d) ^ 2 / (tt d) ^ 2 + 4 * (2 * d) * m + 3 * (2 * d) := by
  have ht := tt_pos hd
  have hsq := tt_sq hd
  rw [radial_sum (fun q => (Lψ d (φn d (m + 2)) q) ^ 2) (m + 3)
    (fun q hq => by simp [Lψ_φn_gt (show m + 2 + 1 < q by omega)])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have e0 : ((sphere d 0).card : ℝ) * (Lψ d (φn d (m + 2)) 0) ^ 2 = (2 * d) ^ 2 / tt d ^ 2 := by
    rw [sphere_zero, Finset.card_singleton, Lψ_zero, φn_mem (by omega) (by omega)]
    push_cast
    field_simp
  have e4 : ((sphere d (m + 3)).card : ℝ) * (Lψ d (φn d (m + 2)) (m + 3)) ^ 2 = 2 * d := by
    rw [show m + 3 = (m + 2) + 1 from rfl, card_sphere, Lψ_succ,
      φn_gt (show m + 2 < m + 2 + 2 by omega), φn_mem (by omega) (le_refl _), ← hsq]
    field_simp; ring
  have e1 : ((sphere d (m + 2)).card : ℝ) * (Lψ d (φn d (m + 2)) (m + 2)) ^ 2 = 2 * d := by
    rw [show m + 2 = (m + 1) + 1 from rfl, card_sphere, Lψ_succ,
      φn_gt (show m + 1 + 1 < m + 1 + 2 by omega), φn_mem (by omega) (by omega), ← hsq]
    field_simp; ring
  have e2 : ((sphere d (0 + 1)).card : ℝ) * (Lψ d (φn d (m + 2)) (0 + 1)) ^ 2 = 2 * d := by
    rw [card_sphere, Lψ_succ, φn_zero, φn_mem (by omega) (by omega), ← hsq]
    field_simp; ring
  have e3 : ∀ j ∈ Finset.range m, ((sphere d (j + 1 + 1)).card : ℝ) *
      (Lψ d (φn d (m + 2)) (j + 1 + 1)) ^ 2 = 4 * (2 * d) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [card_sphere, Lψ_succ, φn_mem (by omega) (by omega), φn_mem (by omega) (by omega), ← hsq]
    field_simp; ring
  rw [e0, e1, e2, e4, Finset.sum_congr rfl e3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring


/-! ### the test vector -/

lemma S0_pos (hd : 1 ≤ d) (m : ℕ) : 0 < ∑' g : FreeGroup (Fin d), (φn d (m + 2) g.norm) ^ 2 := by
  rw [S0_eq hd]
  have := tt_pos hd
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  positivity

noncomputable def σn (d m : ℕ) : ℝ := Real.sqrt (∑' g : FreeGroup (Fin d), (φn d (m + 2) g.norm) ^ 2)

lemma σn_pos (hd : 1 ≤ d) (m : ℕ) : 0 < σn d m := Real.sqrt_pos.mpr (S0_pos hd m)

lemma σn_sq (hd : 1 ≤ d) (m : ℕ) :
    σn d m ^ 2 = ∑' g : FreeGroup (Fin d), (φn d (m + 2) g.norm) ^ 2 :=
  Real.sq_sqrt (S0_pos hd m).le

noncomputable def ξr (d m : ℕ) (g : FreeGroup (Fin d)) : ℝ := φn d (m + 2) g.norm / σn d m

lemma ξr_supp {m : ℕ} {g : FreeGroup (Fin d)} (hg : g ∉ ball d (m + 2)) : ξr d m g = 0 := by
  rw [mem_ball] at hg
  simp only [ξr, φn_gt (show m + 2 < g.norm by omega), zero_div]

lemma summable_supp {m : ℕ} {f : FreeGroup (Fin d) → ℝ} (h : ∀ g ∉ ball d (m + 2), f g = 0) :
    Summable f := summable_of_ne_finset_zero h

lemma ξr_sq_sum (hd : 1 ≤ d) (m : ℕ) : ∑' g : FreeGroup (Fin d), (ξr d m g) ^ 2 = 1 := by
  have hσ := σn_pos hd m
  simp only [ξr, div_pow]
  rw [tsum_div_const, ← σn_sq hd m, div_self (by positivity)]

/-- the correlation `c(z) = ⟨ξ, λ(z) ξ⟩` -/
noncomputable def cc (d m : ℕ) (z : FreeGroup (Fin d)) : ℝ :=
  ∑' g : FreeGroup (Fin d), ξr d m g * ξr d m (z⁻¹ * g)

lemma cc_one (hd : 1 ≤ d) (m : ℕ) : cc d m 1 = 1 := by
  simp only [cc, inv_one, one_mul, ← sq]
  exact ξr_sq_sum hd m

lemma summable_cc_term (m : ℕ) (z : FreeGroup (Fin d)) :
    Summable (fun g : FreeGroup (Fin d) => ξr d m g * ξr d m (z⁻¹ * g)) :=
  summable_supp (m := m) (fun g hg => by rw [ξr_supp hg, zero_mul])

lemma Lξ (m : ℕ) (g : FreeGroup (Fin d)) :
    ∑ a : Ltr d, ξr d m (ltr a * g) = Lψ d (φn d (m + 2)) g.norm / σn d m := by
  simp only [ξr]
  rw [← Finset.sum_div, L_radial]

lemma sum_ltr_iv {M : Type*} [AddCommMonoid M] (F : Ltr d → M) : ∑ a, F (iv a) = ∑ a, F a :=
  Equiv.sum_comp (Function.Involutive.toPerm iv iv_iv) F

lemma sum_cc_ltr (hd : 1 ≤ d) (m : ℕ) :
    ∑ a : Ltr d, cc d m (ltr a) =
      (∑' g : FreeGroup (Fin d), φn d (m + 2) g.norm * Lψ d (φn d (m + 2)) g.norm) /
        (∑' g : FreeGroup (Fin d), (φn d (m + 2) g.norm) ^ 2) := by
  have hσ := σn_pos hd m
  simp only [cc]
  rw [← Summable.tsum_finsetSum (fun a _ => summable_cc_term m (ltr a))]
  have : ∀ g : FreeGroup (Fin d), ∑ a : Ltr d, ξr d m g * ξr d m ((ltr a)⁻¹ * g) =
      (φn d (m + 2) g.norm * Lψ d (φn d (m + 2)) g.norm) / σn d m ^ 2 := by
    intro g
    rw [← Finset.mul_sum]
    have h2 : ∑ a : Ltr d, ξr d m ((ltr a)⁻¹ * g) = ∑ a : Ltr d, ξr d m (ltr a * g) := by
      rw [← sum_ltr_iv (fun a => ξr d m (ltr a * g))]
      simp only [ltr_iv]
    rw [h2, Lξ]
    simp only [ξr]
    field_simp
  simp_rw [this]
  rw [tsum_div_const, σn_sq hd m]

lemma sum_cc_ltr2 (hd : 1 ≤ d) (m : ℕ) :
    ∑ x : Ltr d, ∑ y : Ltr d, cc d m (ltr x * ltr y) =
      (∑' g : FreeGroup (Fin d), (Lψ d (φn d (m + 2)) g.norm) ^ 2) /
        (∑' g : FreeGroup (Fin d), (φn d (m + 2) g.norm) ^ 2) := by
  have hσ := σn_pos hd m
  -- translate each correlation
  have htr : ∀ x y : Ltr d, cc d m (ltr x * ltr y) =
      ∑' h : FreeGroup (Fin d), ξr d m (ltr x * h) * ξr d m (ltr (iv y) * h) := by
    intro x y
    simp only [cc]
    rw [← (Equiv.mulLeft (ltr x)).tsum_eq]
    congr 1; ext h
    simp only [Equiv.coe_mulLeft, mul_inv_rev, ← ltr_iv]
    congr 2
    simp only [ltr_iv, mul_assoc, inv_mul_cancel_left]
  simp_rw [htr]
  have hs : ∀ x y : Ltr d, Summable (fun h : FreeGroup (Fin d) =>
      ξr d m (ltr x * h) * ξr d m (ltr (iv y) * h)) := by
    intro x y
    have := summable_cc_term m (ltr x * ltr y)
    rw [← (Equiv.mulLeft (ltr x)).summable_iff] at this
    convert this using 2 with h
    simp only [Function.comp_apply, Equiv.coe_mulLeft, mul_inv_rev, ← ltr_iv]
    congr 2
    simp only [ltr_iv, mul_assoc, inv_mul_cancel_left]
  rw [Finset.sum_congr rfl (fun x _ =>
    (Summable.tsum_finsetSum (fun y _ => hs x y)).symm)]
  rw [← Summable.tsum_finsetSum (fun x _ => by
    exact summable_sum (fun y _ => hs x y))]
  have : ∀ h : FreeGroup (Fin d), ∑ x : Ltr d, ∑ y : Ltr d,
      ξr d m (ltr x * h) * ξr d m (ltr (iv y) * h) =
      (Lψ d (φn d (m + 2)) h.norm) ^ 2 / σn d m ^ 2 := by
    intro h
    rw [← Finset.sum_mul_sum, sum_ltr_iv (fun y => ξr d m (ltr y * h)), Lξ]
    field_simp
  simp_rw [this]
  rw [tsum_div_const, σn_sq hd m]


/-! ### the product vector on `G r d` -/

lemma tsum_pi_prod {r : ℕ} (T : Finset (FreeGroup (Fin d)))
    (u : Fin r → FreeGroup (Fin d) → ℝ) (hu : ∀ i z, z ∉ T → u i z = 0) :
    ∑' h : G r d, ∏ i, u i (h i) = ∏ i, ∑' z, u i z := by
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ => T))]
  · rw [← Finset.prod_univ_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [tsum_eq_sum (s := T) (fun z hz => hu i z hz)]
  · intro h hh
    rw [Fintype.mem_piFinset] at hh
    simp only [not_forall] at hh
    obtain ⟨i, hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hu i _ hi)

noncomputable def ζfun (r d m : ℕ) (h : G r d) : ℂ := ((∏ i, ξr d m (h i) : ℝ) : ℂ)

lemma ζfun_supp {r m : ℕ} {h : G r d} (hh : h ∉ Fintype.piFinset (fun _ => ball d (m + 2))) :
    ζfun r d m h = 0 := by
  rw [Fintype.mem_piFinset] at hh
  simp only [not_forall] at hh
  obtain ⟨i, hi⟩ := hh
  simp only [ζfun, Complex.ofReal_eq_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ξr_supp hi)

lemma ζ_mem (r m : ℕ) : Memℓp (ζfun r d m) 2 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := Fintype.piFinset (fun _ => ball d (m + 2)))
  intro h hh
  rw [ζfun_supp hh, norm_zero]
  simp

noncomputable def ζ (r d m : ℕ) : L2 (G r d) := ⟨ζfun r d m, ζ_mem r m⟩

lemma ζ_apply (r m : ℕ) (h : G r d) : (ζ r d m) h = ζfun r d m h := rfl

lemma ζ_norm_sq (hd : 1 ≤ d) (r m : ℕ) : ‖ζ r d m‖ ^ 2 = 1 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (ζ r d m)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1]
  have : ∀ h : G r d, ‖(ζ r d m) h‖ ^ 2 = ∏ i, (ξr d m (h i)) ^ 2 := by
    intro h
    rw [ζ_apply, ζfun, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  simp_rw [this]
  rw [tsum_pi_prod (ball d (m + 2)) (fun _ z => (ξr d m z) ^ 2)
    (fun i z hz => by simp [ξr_supp hz])]
  simp [ξr_sq_sum hd m]

lemma inner_ζ (r m : ℕ) (g : G r d) :
    inner ℂ (ζ r d m) (leftReg g (ζ r d m)) = ((∏ i, cc d m (g i) : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  have : ∀ h : G r d, inner ℂ ((ζ r d m) h) ((leftReg g (ζ r d m)) h) =
      ((∏ i, (ξr d m (h i) * ξr d m ((g i)⁻¹ * h i)) : ℝ) : ℂ) := by
    intro h
    rw [leftReg_apply, ζ_apply, ζ_apply, RCLike.inner_apply, ζfun, ζfun, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Finset.prod_mul_distrib, mul_comm]
    rfl
  simp_rw [this]
  rw [← Complex.ofReal_tsum]
  congr 1
  rw [tsum_pi_prod (ball d (m + 2)) (fun i z => ξr d m z * ξr d m ((g i)⁻¹ * z))
    (fun i z hz => by simp [ξr_supp hz])]
  rfl

lemma prod_cc_same (hd : 1 ≤ d) {r : ℕ} (m : ℕ) (j : Fin r) (x y : Ltr d) :
    ∏ i, cc d m ((ej j x * ej j y : G r d) i) = cc d m (ltr x * ltr y) := by
  rw [Finset.prod_eq_single j (fun i _ hi => by
    simp only [ej, Pi.mul_apply, Pi.mulSingle_eq_of_ne hi, mul_one, cc_one hd])
    (by simp)]
  simp [ej]

lemma prod_cc_mixed (hd : 1 ≤ d) {r : ℕ} (m : ℕ) {j l : Fin r} (hjl : j ≠ l) (x y : Ltr d) :
    ∏ i, cc d m ((ej j x * ej l y : G r d) i) = cc d m (ltr x) * cc d m (ltr y) := by
  rw [Finset.prod_eq_mul j l hjl (fun i _ hi => by
    simp only [ej, Pi.mul_apply, Pi.mulSingle_eq_of_ne hi.1, Pi.mulSingle_eq_of_ne hi.2,
      mul_one, cc_one hd]) (by simp) (by simp)]
  simp [ej, Pi.mulSingle_eq_of_ne hjl, Pi.mulSingle_eq_of_ne (Ne.symm hjl)]


/-! ### the test matrix and the lower bound -/

variable {r : ℕ}

noncomputable def fac (s : S r d) : Fin r := ((Equiv.ofBijective _ (bS_bijective (r := r) (d := d))).symm s).1

lemma fac_bS (b : Branch r d) : fac (bS b) = b.1 := by
  simp only [fac]
  rw [show (Equiv.ofBijective _ (bS_bijective (r := r) (d := d))).symm (bS b) = b from
    (Equiv.ofBijective _ bS_bijective).symm_apply_apply b]

/-- the test matrix with off-diagonal same-factor entries `p` and cross-factor entries `q` -/
noncomputable def A0 (r d : ℕ) (p q : ℝ) : Matrix (S r d) (S r d) ℂ :=
  fun s t => if s = t then 0 else if fac s = fac t then (p : ℂ) else (q : ℂ)

lemma A0_bS (p q : ℝ) (j l : Fin r) (x y : Ltr d) :
    A0 r d p q (bS (j, iv x)) (bS (l, y)) =
      if j = l then (if y = iv x then 0 else (p : ℂ)) else (q : ℂ) := by
  simp only [A0, fac_bS]
  have hinj : bS (j, iv x) = bS (l, y) ↔ j = l ∧ y = iv x := by
    rw [bS_bijective.1.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  by_cases hjl : j = l
  · subst hjl
    by_cases hy : y = iv x
    · rw [if_pos (hinj.mpr ⟨rfl, hy⟩), if_pos rfl, if_pos hy]
    · rw [if_neg (fun h => hy (hinj.mp h).2), if_pos rfl, if_pos rfl, if_neg hy]
  · rw [if_neg (fun h => hjl (hinj.mp h).1), if_neg hjl, if_neg hjl]

lemma sum_ite_iv (b : Ltr d) (c : ℝ) :
    ∑ y : Ltr d, (if y = b then (0 : ℝ) else c) = (2 * d - 1) * c := by
  have : ∀ y : Ltr d, (if y = b then (0 : ℝ) else c) = c - (if y = b then c else 0) := by
    intro y; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, card_univ_ltr]
  simp only [Finset.mem_univ, if_true, nsmul_eq_mul]
  push_cast; ring

lemma sum_ite_fin (X Y : ℝ) :
    ∑ j : Fin r, ∑ l : Fin r, (if j = l then X else Y) = r * X + r * (r - 1) * Y := by
  have : ∀ j l : Fin r, (if j = l then X else Y) = Y + (if j = l then X - Y else 0) := by
    intro j l; split_ifs <;> ring
  simp_rw [this]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma A0_admissible (p q : ℝ) (hpq : r * (2 * d) * (2 * d - 1) * p ^ 2 +
    r * (r - 1) * (2 * d) ^ 2 * q ^ 2 = 1) : Admissible (A0 r d p q) := by
  refine ⟨?_, ?_, ?_⟩
  · ext s t
    simp only [Matrix.conjTranspose_apply, A0]
    by_cases hst : s = t
    · subst hst; simp
    · rw [if_neg hst, if_neg (Ne.symm hst)]
      by_cases hf : fac s = fac t
      · rw [if_pos hf, if_pos hf.symm, Complex.star_def, Complex.conj_ofReal]
      · rw [if_neg hf, if_neg (Ne.symm hf), Complex.star_def, Complex.conj_ofReal]
  · simp [Matrix.trace, A0]
  · unfold hsNorm
    rw [Real.sqrt_eq_one, reindex (fun s t => ‖A0 r d p q s t‖ ^ 2)]
    simp_rw [A0_bS]
    have : ∀ (j l : Fin r) (x y : Ltr d),
        ‖(if j = l then (if y = iv x then 0 else (p : ℂ)) else (q : ℂ))‖ ^ 2 =
        if j = l then (if y = iv x then 0 else p ^ 2) else q ^ 2 := by
      intro j l x y
      split_ifs <;> simp [Complex.norm_real, sq_abs]
    simp_rw [this]
    have h2 : ∀ j l : Fin r, ∑ x : Ltr d, ∑ y : Ltr d,
        (if j = l then (if y = iv x then (0 : ℝ) else p ^ 2) else q ^ 2) =
        if j = l then (2 * d) * ((2 * d - 1) * p ^ 2) else (2 * d) * ((2 * d) * q ^ 2) := by
      intro j l
      by_cases hjl : j = l
      · simp only [hjl, if_true]
        simp_rw [sum_ite_iv]
        rw [Finset.sum_const, card_univ_ltr, nsmul_eq_mul]; push_cast; ring
      · simp only [hjl, if_false]
        rw [Finset.sum_const, Finset.sum_const, card_univ_ltr, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring
    simp_rw [h2]
    rw [sum_ite_fin]
    linarith [hpq]


lemma re_inner_le_Gamma (A : Matrix (S r d) (S r d) ℂ) (hA : Admissible A) (v : L2 (G r d))
    (hv : ‖v‖ ^ 2 = 1) :
    (inner ℂ v ((∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d))) v)).re ≤
      GammaRD r d := by
  have hb : BddAbove ((fun A : Matrix (S r d) (S r d) ℂ =>
      ‖∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d))‖) '' {A | Admissible A}) :=
    ⟨Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r), by rintro _ ⟨B, hB, rfl⟩; exact Q_bound B hB⟩
  set T := ∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d))
  calc (inner ℂ v (T v)).re ≤ ‖inner ℂ v (T v)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by gcongr; exact T.le_opNorm v
    _ = ‖T‖ := by rw [mul_comm ‖T‖, ← mul_assoc, ← sq, hv, one_mul]
    _ ≤ GammaRD r d := le_csSup hb ⟨A, hA, rfl⟩

lemma inner_Q_eq (B : Matrix (S r d) (S r d) ℂ) (v : L2 (G r d)) :
    inner ℂ v ((∑ s, ∑ t, B s t • leftReg (((s : G r d))⁻¹ * (t : G r d))) v) =
      ∑ j, ∑ l, ∑ x, ∑ y, B (bS (j, iv x)) (bS (l, y)) *
        inner ℂ v (leftReg (ej j x * ej l y) v) := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum,
    inner_smul_right]
  rw [reindex (fun s t => B s t * inner ℂ v (leftReg (((s : G r d))⁻¹ * (t : G r d)) v))]
  simp only [bS_val, ej_iv, inv_inv]

lemma A0_bS_real (p q : ℝ) (j l : Fin r) (x y : Ltr d) :
    A0 r d p q (bS (j, iv x)) (bS (l, y)) =
      ((if j = l then (if y = iv x then 0 else p) else q : ℝ) : ℂ) := by
  rw [A0_bS]; split_ifs <;> simp

lemma value_A0 (hd : 1 ≤ d) (m : ℕ) (p q : ℝ) :
    inner ℂ (ζ r d m) ((∑ s, ∑ t, A0 r d p q s t • leftReg (((s : G r d))⁻¹ * (t : G r d)))
      (ζ r d m)) =
      ((r * p * (∑ x : Ltr d, ∑ y : Ltr d, cc d m (ltr x * ltr y) - 2 * d) +
        r * (r - 1) * q * (∑ a : Ltr d, cc d m (ltr a)) ^ 2 : ℝ) : ℂ) := by
  rw [inner_Q_eq]
  simp_rw [A0_bS_real, inner_ζ]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have h1 : ∀ j l : Fin r, ∑ x : Ltr d, ∑ y : Ltr d,
      (if j = l then (if y = iv x then 0 else p) else q) *
        (∏ i, cc d m ((ej j x * ej l y : G r d) i)) =
      (if j = l then p * (∑ x : Ltr d, ∑ y : Ltr d, cc d m (ltr x * ltr y) - 2 * d)
        else q * (∑ a : Ltr d, cc d m (ltr a)) ^ 2) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl
      simp only [if_true, prod_cc_same hd]
      have : ∀ x y : Ltr d, (if y = iv x then 0 else p) * cc d m (ltr x * ltr y) =
          p * cc d m (ltr x * ltr y) - (if y = iv x then p * cc d m (ltr x * ltr y) else 0) := by
        intro x y; split_ifs <;> ring
      simp_rw [this]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hdiag : ∑ x : Ltr d, p * cc d m (ltr x * ltr (iv x)) = p * (2 * d) := by
        simp_rw [ltr_iv, mul_inv_cancel, cc_one hd]
        rw [Finset.sum_const, card_univ_ltr, nsmul_eq_mul]
        push_cast; ring
      rw [hdiag]
      simp_rw [← Finset.mul_sum]
      ring
    · simp only [hjl, if_false, prod_cc_mixed hd m hjl]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
  simp_rw [h1]
  rw [sum_ite_fin]
  ring


/-- the lower bound (63)/(75) -/
theorem Gamma_lower (hr : 2 ≤ r) (hd : 2 ≤ d) :
    (r : ℝ) * (3 * (2 * d : ℝ) - 4) ^ 2 / ((2 * d : ℝ) * (2 * d - 1)) +
      16 * r * (r - 1) * (1 - 1 / (2 * d : ℝ)) ^ 2 ≤ GammaRD r d ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set kR : ℝ := 2 * d with hkR
  have hk4 : 4 ≤ kR := by rw [hkR]; linarith
  set t := tt d with ht
  have htpos : 0 < t := tt_pos hd1
  have htsq : t ^ 2 = kR - 1 := tt_sq hd1
  set TT : ℝ := (r : ℝ) * (3 * kR - 4) ^ 2 / (kR * (kR - 1)) +
      16 * r * (r - 1) * (1 - 1 / kR) ^ 2 with hTT
  have hTTpos : 0 < TT := by
    have h1 : 0 < (r : ℝ) * (3 * kR - 4) ^ 2 / (kR * (kR - 1)) := by
      apply div_pos
      · apply mul_pos (by linarith); nlinarith
      · nlinarith
    have h2 : 0 ≤ 16 * (r : ℝ) * (r - 1) * (1 - 1 / kR) ^ 2 := by
      apply mul_nonneg
      · apply mul_nonneg (by linarith) (by linarith)
      · positivity
    linarith
  set ℓ0 := Real.sqrt TT with hℓ0
  have hℓ0pos : 0 < ℓ0 := Real.sqrt_pos.mpr hTTpos
  have hℓ0sq : ℓ0 ^ 2 = TT := Real.sq_sqrt hTTpos.le
  set p : ℝ := (3 * kR - 4) / (ℓ0 * kR * (kR - 1)) with hp
  set q : ℝ := 4 * (kR - 1) / (ℓ0 * kR ^ 2) with hq
  have hk1 : 0 < kR - 1 := by linarith
  have hk0 : 0 < kR := by linarith
  have hk0' : kR ≠ 0 := hk0.ne'
  have hk1' : kR - 1 ≠ 0 := hk1.ne'
  have hℓ0' : ℓ0 ≠ 0 := hℓ0pos.ne'
  have htne : t ≠ 0 := htpos.ne'
  have hpq : r * (2 * d) * (2 * d - 1) * p ^ 2 + r * (r - 1) * (2 * d) ^ 2 * q ^ 2 = 1 := by
    rw [← hkR]
    have e1 : (r : ℝ) * kR * (kR - 1) * p ^ 2 =
        ((r : ℝ) * (3 * kR - 4) ^ 2 / (kR * (kR - 1))) / ℓ0 ^ 2 := by
      rw [hp]; field_simp
    have e2 : (r : ℝ) * (r - 1) * kR ^ 2 * q ^ 2 =
        (16 * r * (r - 1) * (1 - 1 / kR) ^ 2) / ℓ0 ^ 2 := by
      rw [hq]; field_simp; ring
    rw [e1, e2, ← add_div, ← hTT, hℓ0sq, div_self hTTpos.ne']
  have hadm := A0_admissible (r := r) (d := d) p q hpq
  -- the values along the test vectors
  have hV : ∀ m : ℕ, r * p * ((kR + (4 * m + 3) * t ^ 2) / (m + 2) - kR) +
      r * (r - 1) * q * (2 * t * (m + 1) / (m + 2)) ^ 2 ≤ GammaRD r d := by
    intro m
    have h1 := re_inner_le_Gamma (A0 r d p q) hadm (ζ r d m) (ζ_norm_sq hd1 r m)
    rw [value_A0 hd1 m p q, Complex.ofReal_re] at h1
    rw [sum_cc_ltr2 hd1 m, sum_cc_ltr hd1 m, S0_eq hd1, S1_eq hd1, S2_eq hd1] at h1
    simp only [← ht, ← hkR] at h1
    convert h1 using 3
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
  -- limit
  set F : ℝ → ℝ := fun e => r * p * (4 * t ^ 2 + (kR - 5 * t ^ 2) * e - kR) +
      r * (r - 1) * q * (2 * t * (1 - e)) ^ 2 with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have he : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    refine this.congr (fun m => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hlim := (hFc.tendsto 0).comp he
  have hF0 : F 0 = ℓ0 := by
    rw [hF]
    simp only [mul_zero, add_zero, sub_zero, mul_one]
    rw [mul_pow, htsq]
    have : ℓ0 = TT / ℓ0 := by rw [eq_div_iff hℓ0pos.ne', ← sq, hℓ0sq]
    rw [this, hp, hq, hTT]
    field_simp
    ring
  rw [hF0] at hlim
  have hle : ℓ0 ≤ GammaRD r d := by
    refine le_of_tendsto' hlim (fun m => ?_)
    refine le_trans (le_of_eq ?_) (hV m)
    show F (1 / ((m : ℝ) + 2)) = _
    rw [hF]
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  calc TT = ℓ0 ^ 2 := hℓ0sq.symm
    _ ≤ GammaRD r d ^ 2 := pow_le_pow_left₀ hℓ0pos.le hle 2

end P52

namespace P53
open P51 P52 Filter Topology

lemma Gamma_le (r d : ℕ) : GammaRD r d ≤ Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) := by
  unfold GammaRD
  apply Real.sSup_le
  · rintro _ ⟨A, hA, rfl⟩; exact P51.Q_bound A hA
  · positivity

lemma Gamma_nonneg (r d : ℕ) : 0 ≤ GammaRD r d := by
  unfold GammaRD
  apply Real.sSup_nonneg
  rintro _ ⟨A, hA, rfl⟩; exact norm_nonneg _

lemma Gamma_sq_le (r d : ℕ) (hr : 1 ≤ r) : GammaRD r d ^ 2 ≤ 16 * (r : ℝ) ^ 2 - 7 * r := by
  have h0 := Gamma_nonneg r d
  have h1 := Gamma_le r d
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 ≤ 16 * (r : ℝ) ^ 2 - 7 * r := by nlinarith
  calc GammaRD r d ^ 2 ≤ (Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = _ := Real.sq_sqrt hpos

lemma gap_bound (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    16 * (r : ℝ) ^ 2 - 7 * r - ((r : ℝ) * (3 * (2 * d : ℝ) - 4) ^ 2 / ((2 * d : ℝ) * (2 * d - 1)) +
        16 * r * (r - 1) * (1 - 1 / (2 * d : ℝ)) ^ 2) ≤ 16 * (r : ℝ) ^ 2 / d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk4 : 4 ≤ (2 * d : ℝ) := by linarith
  have hk0 : 0 < (2 * d : ℝ) := by linarith
  have hk1 : 0 < (2 * d : ℝ) - 1 := by linarith
  have hk0' : (2 * d : ℝ) ≠ 0 := hk0.ne'
  have hk1' : (2 * d : ℝ) - 1 ≠ 0 := hk1.ne'
  have e : 16 * (r : ℝ) ^ 2 - 7 * r - ((r : ℝ) * (3 * (2 * d : ℝ) - 4) ^ 2 /
      ((2 * d : ℝ) * (2 * d - 1)) + 16 * r * (r - 1) * (1 - 1 / (2 * d : ℝ)) ^ 2) =
      r * (15 * (2 * d : ℝ) - 16) / ((2 * d : ℝ) * (2 * d - 1)) +
        16 * r * (r - 1) * (2 * (2 * d : ℝ) - 1) / (2 * d : ℝ) ^ 2 := by
    field_simp; ring
  rw [e]
  have h1 : (r : ℝ) * (15 * (2 * d : ℝ) - 16) / ((2 * d : ℝ) * (2 * d - 1)) ≤
      16 * r / (2 * d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
  have h2 : 16 * (r : ℝ) * (r - 1) * (2 * (2 * d : ℝ) - 1) / (2 * d : ℝ) ^ 2 ≤
      32 * r * (r - 1) / (2 * d : ℝ) := by
    have hrr : 0 ≤ (r : ℝ) * (r - 1) * (2 * d) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk0.le
    rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith [hrr]
  have h3 : 16 * (r : ℝ) / (2 * d : ℝ) + 32 * r * (r - 1) / (2 * d : ℝ) ≤ 16 * (r : ℝ) ^ 2 / d := by
    have hrd : 0 ≤ (r : ℝ) * d := by positivity
    rw [← add_div, div_le_div_iff₀ hk0 (by positivity)]; nlinarith [hrd]
  linarith

theorem thm52 :
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d → GammaRD r d ^ 2 ≤ 16 * (r : ℝ) ^ 2 - 7 * r) ∧
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      (r : ℝ) * (3 * (2 * d : ℝ) - 4) ^ 2 / ((2 * d : ℝ) * (2 * d - 1)) +
        16 * r * (r - 1) * (1 - 1 / (2 * d : ℝ)) ^ 2 ≤ GammaRD r d ^ 2) ∧
    (∀ r : ℕ, 2 ≤ r →
      Tendsto (fun d : ℕ => GammaRD r d ^ 2) atTop (𝓝 (16 * (r : ℝ) ^ 2 - 7 * r))) ∧
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      0 ≤ 16 * (r : ℝ) ^ 2 - 7 * r - GammaRD r d ^ 2 ∧
      16 * (r : ℝ) ^ 2 - 7 * r - GammaRD r d ^ 2 ≤ 16 * (r : ℝ) ^ 2 / d) := by
  refine ⟨fun r d hr hd => Gamma_sq_le r d (by omega), fun r d hr hd => P52.Gamma_lower hr hd,
    ?_, ?_⟩
  · intro r hr
    have hlim : Tendsto (fun d : ℕ => 16 * (r : ℝ) ^ 2 - 7 * r - 16 * (r : ℝ) ^ 2 / d) atTop
        (𝓝 (16 * (r : ℝ) ^ 2 - 7 * r)) := by
      have : Tendsto (fun d : ℕ => 16 * (r : ℝ) ^ 2 / d) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using (tendsto_const_nhds (x := 16 * (r : ℝ) ^ 2 - 7 * r)).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with d hd
      have h1 := P52.Gamma_lower hr hd
      have h2 := gap_bound r d hr hd
      linarith
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact Gamma_sq_le r d (by omega)
  · intro r d hr hd
    constructor
    · linarith [Gamma_sq_le r d (by omega)]
    · linarith [P52.Gamma_lower hr hd, gap_bound r d hr hd]

end P53

namespace P54
open P51 P52 P53

lemma L_ge (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) : 9 * (r : ℝ) * (r - 1) ≤ GammaRD r d ^ 2 := by
  have h := P52.Gamma_lower hr hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 ≤ (r : ℝ) * (3 * (2 * d : ℝ) - 4) ^ 2 / ((2 * d : ℝ) * (2 * d - 1)) := by
    apply div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)); nlinarith
  have h2 : 1 / (2 * d : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : (3 / 4 : ℝ) ≤ 1 - 1 / (2 * d : ℝ) := by linarith
  have h4 : (9 / 16 : ℝ) ≤ (1 - 1 / (2 * d : ℝ)) ^ 2 := by nlinarith
  have hrr : 0 ≤ (r : ℝ) * (r - 1) := mul_nonneg (by linarith) (by linarith)
  have h5 : 9 * (r : ℝ) * (r - 1) ≤ 16 * r * (r - 1) * (1 - 1 / (2 * d : ℝ)) ^ 2 := by
    nlinarith
  linarith

lemma part1 (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (C : ℝ)
    (hC : GammaRD r d ≤ C) (hD : Real.log 2 - ε ≤ Dcert r (2 * r * d) C) :
    1 / (2 * (Real.exp ε - 1)) ≤ (r : ℝ) ∧
      9 * (r : ℝ) * (r - 1) / (Real.exp (ε / 2) - 1) ≤ (2 * r * d : ℝ) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set K : ℝ := 2 * r * d with hK
  have hK4 : 4 * r ≤ K := by rw [hK]; nlinarith
  have hKpos : 0 < K := by nlinarith
  have hrpos : (0 : ℝ) < r := by linarith
  have ha1 : 1 ≤ 1 + C ^ 2 / K := by
    have : 0 ≤ C ^ 2 / K := by positivity
    linarith
  have hMr : 2 * Mrk r K * r = (r + 1) * K ^ 2 - 2 * r * K + 2 * r := by
    unfold Mrk; field_simp
  have h2M : K ^ 2 ≤ 2 * Mrk r K := by
    have h : K ^ 2 * r ≤ 2 * Mrk r K * r := by rw [hMr]; nlinarith
    exact le_of_mul_le_mul_right h hrpos
  have hMpos : 0 < Mrk r K := by nlinarith
  have hX : 0 < K ^ 2 / (Mrk r K * (1 + C ^ 2 / K) ^ 2) := by positivity
  have hE : 2 * Mrk r K * (1 + C ^ 2 / K) ^ 2 ≤ K ^ 2 * Real.exp ε := by
    have h1 := Real.exp_le_exp.mpr hD
    unfold Dcert at h1
    rw [Real.exp_log hX, Real.exp_sub, Real.exp_log (by norm_num),
      div_le_div_iff₀ (Real.exp_pos ε) (by positivity)] at h1
    linarith
  have ha2 : 1 ≤ (1 + C ^ 2 / K) ^ 2 := by nlinarith
  have hE1 : 0 < Real.exp ε - 1 := by
    have := Real.add_one_lt_exp (ne_of_gt hε); linarith
  constructor
  · -- `r ≥ 1/(2(e^ε − 1))`
    have h2 : 2 * Mrk r K ≤ K ^ 2 * Real.exp ε := by nlinarith
    have h3 : (r + 1) * K ^ 2 - 2 * r * K + 2 * r ≤ r * K ^ 2 * Real.exp ε := by
      rw [← hMr]; nlinarith
    have h4 : 0 ≤ K ^ 2 / 2 - 2 * r * K + 2 * r := by nlinarith
    have h5 : 0 ≤ K ^ 2 * (2 * r * (Real.exp ε - 1) - 1) := by nlinarith
    have h6 : 0 ≤ 2 * r * (Real.exp ε - 1) - 1 := by
      by_contra hneg
      have hneg' := not_le.mp hneg
      have : K ^ 2 * (2 * r * (Real.exp ε - 1) - 1) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg'
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  · -- `K ≥ 9 r (r − 1)/(e^{ε/2} − 1)`
    have h1 : K ^ 2 * (1 + C ^ 2 / K) ^ 2 ≤ K ^ 2 * Real.exp ε := by nlinarith
    have h2 : (1 + C ^ 2 / K) ^ 2 ≤ Real.exp ε := le_of_mul_le_mul_left h1 (by positivity)
    have hsq : Real.exp (ε / 2) ^ 2 = Real.exp ε := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h3 : 1 + C ^ 2 / K ≤ Real.exp (ε / 2) :=
      le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (by rw [hsq]; exact h2)
    have hG := L_ge r d hr hd
    have hG0 := Gamma_nonneg r d
    have hC2 : GammaRD r d ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hG0 hC 2
    have h4 : 9 * (r : ℝ) * (r - 1) / K ≤ Real.exp (ε / 2) - 1 := by
      have : 9 * (r : ℝ) * (r - 1) / K ≤ C ^ 2 / K :=
        div_le_div_of_nonneg_right (by linarith) hKpos.le
      linarith
    have hE2 : 0 < Real.exp (ε / 2) - 1 := by
      have := Real.add_one_lt_exp (ne_of_gt (half_pos hε)); linarith
    rw [div_le_iff₀ hKpos] at h4
    rw [div_le_iff₀ hE2]
    linarith

lemma exp_sub_one_le {x : ℝ} (hx : 0 < x) (hx2 : x < Real.log 2) : Real.exp x - 1 ≤ 2 * x := by
  have h := Real.add_one_le_exp (-x)
  have hEle : Real.exp x ≤ 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.mpr hx2.le
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos x
  nlinarith

theorem prop81 :
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < Real.log 2 → ∀ C : ℝ, GammaRD r d ≤ C →
      Real.log 2 - ε ≤ Dcert r (2 * r * d) C →
      1 / (2 * (Real.exp ε - 1)) ≤ (r : ℝ) ∧
      9 * (r : ℝ) * (r - 1) / (Real.exp (ε / 2) - 1) ≤ (2 * r * d : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < Real.log 2 → ∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      ∀ C : ℝ, GammaRD r d ≤ C → Real.log 2 - ε ≤ Dcert r (2 * r * d) C →
      c / ε ^ 3 ≤ (2 * r * d : ℝ)) := by
  refine ⟨fun r d hr hd ε hε _ C hC hD => part1 r d hr hd ε hε C hC hD, 9 / 32, by norm_num, ?_⟩
  intro ε hε hε2 r d hr hd C hC hD
  obtain ⟨h1, h2⟩ := part1 r d hr hd ε hε C hC hD
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE1 := exp_sub_one_le hε hε2
  have hE2 := exp_sub_one_le (half_pos hε) (by linarith)
  have hE1p : 0 < Real.exp ε - 1 := by
    have := Real.add_one_lt_exp (ne_of_gt hε); linarith
  have hE2p : 0 < Real.exp (ε / 2) - 1 := by
    have := Real.add_one_lt_exp (ne_of_gt (half_pos hε)); linarith
  -- `4 ε r ≥ 1`
  have h4 : 1 ≤ 4 * ε * r := by
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  -- `K ε ≥ 9 r (r − 1)`
  have hKε : 9 * (r : ℝ) * (r - 1) ≤ (2 * r * d : ℝ) * ε := by
    rw [div_le_iff₀ hE2p] at h2
    have hrr : 0 ≤ 9 * (r : ℝ) * (r - 1) := by nlinarith
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hε2' : 0 ≤ ε ^ 2 := sq_nonneg ε
  have h5 : 9 * (r : ℝ) * (r - 1) * ε ^ 2 ≤ (2 * r * d : ℝ) * ε * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hKε hε2'
  have h6 : 1 ≤ (4 * ε * r) ^ 2 := by nlinarith
  nlinarith

end P54


/-- **Proposition 8.1** (cubic scaling within the present route), arXiv:2609.18747v1, p. 30. Let
`r, d ≥ 2`, `K = 2rd`, `0 < ε < log 2`, and suppose `C ≥ Γ_{r,d}` and `D_{r,K,C} ≥ log 2 − ε`. Then
`r ≥ 1/(2(e^ε − 1))` and `K ≥ 9r(r − 1)/(e^{ε/2} − 1)` (90). Consequently `K = Ω(ε⁻³)`, stated with
one constant `c > 0` valid for every `ε ∈ (0, log 2)`: every admissible `(r, d, C)` has
`K ≥ c ε⁻³`. -/
theorem solution :
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < Real.log 2 → ∀ C : ℝ, GammaRD r d ≤ C →
      Real.log 2 - ε ≤ Dcert r (2 * r * d) C →
      1 / (2 * (Real.exp ε - 1)) ≤ (r : ℝ) ∧
      9 * (r : ℝ) * (r - 1) / (Real.exp (ε / 2) - 1) ≤ (2 * r * d : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < Real.log 2 → ∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      ∀ C : ℝ, GammaRD r d ≤ C → Real.log 2 - ε ≤ Dcert r (2 * r * d) C →
      c / ε ^ 3 ≤ (2 * r * d : ℝ)) :=
  P54.prop81
