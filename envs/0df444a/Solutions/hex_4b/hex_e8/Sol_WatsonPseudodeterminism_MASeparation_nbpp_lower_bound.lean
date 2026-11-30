-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.nbpp_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:43:27.855455+00:00
-- url     : https://prove2.me/submissions/06988ef9-72dc-4f3d-ace0-1964d0132b20

import Theorems.hex_30.hex_13.Thm_WatsonPseudodeterminism_MASeparation_LB_core_lower_bound
import Theorems.hex_09.hex_ff.Thm_WatsonPseudodeterminism_MASeparation_LB_goodApprox_of_random
import Theorems.hex_bc.hex_02.Thm_WatsonPseudodeterminism_MASeparation_majority_amplification

open WatsonPseudodeterminism.MASeparation

namespace GlueAux

def comap {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .leaf b => .leaf b
  | .alice bit p q => .alice (bit ∘ f) (comap f g p) (comap f g q)
  | .bob bit p q => .bob (bit ∘ g) (comap f g p) (comap f g q)

theorem eval_comap {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (P : Protocol X Y) (x : X') (y : Y') :
    (comap f g P).eval x y = P.eval (f x) (g y) := by
  induction P with
  | leaf b => rfl
  | alice bit p q ihp ihq =>
    simp only [comap, Protocol.eval, Function.comp]
    split_ifs <;> assumption
  | bob bit p q ihp ihq =>
    simp only [comap, Protocol.eval, Function.comp]
    split_ifs <;> assumption

theorem depth_comap {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (P : Protocol X Y) :
    (comap f g P).depth = P.depth := by
  induction P with
  | leaf b => rfl
  | alice bit p q ihp ihq => simp only [comap, Protocol.depth, ihp, ihq]
  | bob bit p q ihp ihq => simp only [comap, Protocol.depth, ihp, ihq]

theorem acceptance_map {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (D : RandomProtocol X Y)
    (x : X') (y : Y') : acceptance (D.map (comap f g)) x y = acceptance D (f x) (g y) := by
  unfold acceptance
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext P
  simp [eval_comap]

theorem depthBound_map {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (D : RandomProtocol X Y)
    (d : ℕ) (h : DepthBound D d) : DepthBound (D.map (comap f g)) d := by
  intro P hP
  rw [PMF.support_map] at hP
  obtain ⟨Q, hQ, rfl⟩ := hP
  rw [depth_comap]; exact h Q hQ

theorem ma_transfer {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (F : PartialFn X Y) (d : ℕ)
    (h : MAProtocol F d) : MAProtocol (fun x y => F (f x) (g y)) d := by
  obtain ⟨k, D, hk, hdep, h1, h0⟩ := h
  refine ⟨k, fun i => (D i).map (comap f g), hk, fun i => depthBound_map f g _ d (hdep i), ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := h1 (f x) (g y) hxy
    exact ⟨i, by rw [acceptance_map]; exact hi⟩
  · intro x y hxy i
    rw [acceptance_map]; exact h0 (f x) (g y) hxy i

theorem nbpp_transfer {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) (ε : ℝ) (F : PartialFn X Y)
    (d : ℕ) (h : NBPPProtocolErr ε F d) : NBPPProtocolErr ε (fun x y => F (f x) (g y)) d := by
  obtain ⟨k, D, hk, hdep, hgap, h1, h0⟩ := h
  refine ⟨k, fun i => (D i).map (comap f g), hk, fun i => depthBound_map f g _ d (hdep i),
    ?_, ?_, ?_⟩
  · intro x y hxy i
    simp only [acceptance_map]; exact hgap (f x) (g y) hxy i
  · intro x y hxy
    obtain ⟨i, hi⟩ := h1 (f x) (g y) hxy
    exact ⟨i, by rw [acceptance_map]; exact hi⟩
  · intro x y hxy i
    rw [acceptance_map]; exact h0 (f x) (g y) hxy i

theorem nbpp_mono {X Y : Type} (ε : ℝ) (F : PartialFn X Y) (d d' : ℕ) (hdd : d ≤ d')
    (h : NBPPProtocolErr ε F d) : NBPPProtocolErr ε F d' := by
  obtain ⟨k, D, hk, hdep, hgap, h1, h0⟩ := h
  refine ⟨k, D, hk.trans (Nat.pow_le_pow_right (by norm_num) hdd),
    fun i P hP => (hdep i P hP).trans hdd, hgap, h1, h0⟩

end GlueAux

namespace GlueLB

open WatsonPseudodeterminism.MASeparation.LB

theorem outer_add_compl {α : Type} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  simp only [Set.indicator_self_add_compl_apply]
  exact p.tsum_coe

theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  have := outer_add_compl p s
  calc p.toOuterMeasure s ≤ p.toOuterMeasure s + p.toOuterMeasure sᶜ := le_self_add
    _ = 1 := this

theorem err_true {X Y : Type} (D : RandomProtocol X Y) (x : X) (y : Y) :
    (D.toOuterMeasure {P | P.eval x y ≠ true}).toReal = 1 - acceptance D x y := by
  have hs : {P : Protocol X Y | P.eval x y ≠ true} = {P | P.eval x y = true}ᶜ := by
    ext P; simp
  rw [hs]
  unfold acceptance
  have h := outer_add_compl D {P : Protocol X Y | P.eval x y = true}
  have h1 := outer_le_one D {P : Protocol X Y | P.eval x y = true}
  have h2 := outer_le_one D {P : Protocol X Y | P.eval x y = true}ᶜ
  have ha : D.toOuterMeasure {P : Protocol X Y | P.eval x y = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hb : D.toOuterMeasure {P : Protocol X Y | P.eval x y = true}ᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top h2
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_one] at this
  linarith

theorem err_false {X Y : Type} (D : RandomProtocol X Y) (x : X) (y : Y) :
    (D.toOuterMeasure {P | P.eval x y ≠ false}).toReal = acceptance D x y := by
  unfold acceptance
  congr 2
  ext P; simp

theorem mem_slice_full {h m : ℕ} (z : Fin m → Bool) (p : BlockInput h m × BlockInput h m) :
    p ∈ slice (fullRectangle h m) z ↔ gadgetPower p.1 p.2 = z := by
  classical
  unfold slice rectPoints fullRectangle
  simp

theorem slice_nonempty {h m : ℕ} (hh : 1 ≤ h) (z : Fin m → Bool) :
    (slice (fullRectangle h m) z).Nonempty := by
  refine ⟨(fun _ j => decide (j.val = 0), fun i j => z i && decide (j.val = 0)), ?_⟩
  rw [mem_slice_full]
  funext i
  show gadget _ _ = z i
  unfold gadget
  have hs : (∑ j : Fin h, (if (decide (j.val = 0) && (z i && decide (j.val = 0))) then 1 else 0 : ℕ))
      = if z i then 1 else 0 := by
    rw [Finset.sum_eq_single (⟨0, hh⟩ : Fin h)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [this]
    · simp
  rw [hs]; cases z i <;> simp

theorem leftWeight_zeroOne (n : ℕ) : leftWeight (zeroOne n) = n / 2 := by
  unfold leftWeight zeroOne
  have : (Finset.univ.filter (fun i : Fin n => i.val < n / 2 ∧ decide (i.val < n / 2) = true))
      = Finset.univ.filter (fun i : Fin n => i < n / 2) := by
    ext i; simp
  rw [this, Fin.card_filter_val_lt]
  omega

theorem rightWeight_zeroOne (n : ℕ) : rightWeight (zeroOne n) = 0 := by
  unfold rightWeight zeroOne
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; simp only [decide_eq_true_eq, not_and, not_lt]; omega

theorem lifted_zeroOne (r : ℕ) (hev : Even r) (x y : BlockInput (gadgetLength (r * r)) (r * r))
    (hp : gadgetPower x y = zeroOne (r * r)) : liftedFn (r * r) x y = some true := by
  unfold liftedFn outerFn
  rw [hp, leftWeight_zeroOne]
  obtain ⟨s, rfl⟩ := hev
  have : (s + s) * (s + s) / 2 = 2 * s * s := by
    rw [show (s + s) * (s + s) = 2 * (2 * s * s) by ring]; omega
  rw [this]
  rw [if_pos]
  left; push_cast; ring

theorem rpow_neg_nat (d : ℕ) : (2 : ℝ) ^ (-(d : ℝ)) = ((2 : ℝ) ^ d)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

theorem main_r (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hev : Even r) (hd1 : 24 ≤ d)
    (hd2 : (d : ℝ) ≤ r / 100) (hP : NBPPProtocolErr 0.01 (liftedFn (r * r)) d) : False := by
  classical
  obtain ⟨k, D, hk, hdep, hgap, h1, h0⟩ := hP
  have hh : 1 ≤ gadgetLength (r * r) := by
    show 1 ≤ 100 * Nat.clog 2 (r * r)
    have := Nat.clog_pos (b := 2) (n := r * r) (by norm_num) (by nlinarith)
    omega
  set S := slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r)) with hS
  have hSv : ∀ p ∈ S, liftedFn (r * r) p.1 p.2 = some true := by
    intro p hp
    rw [hS, mem_slice_full] at hp
    exact lifted_zeroOne r hev p.1 p.2 hp
  have hchoose : ∀ p ∈ S, ∃ i, 1 - (0.01 : ℝ) ≤ acceptance (D i) p.1 p.2 :=
    fun p hp => h1 p.1 p.2 (hSv p hp)
  obtain ⟨p0, hp0⟩ := slice_nonempty hh (zeroOne (r * r))
  obtain ⟨i0, _⟩ := hchoose p0 hp0
  let c : BlockInput (gadgetLength (r * r)) (r * r) × BlockInput (gadgetLength (r * r)) (r * r) → Fin k := fun p =>
    if hp : p ∈ S then Classical.choose (hchoose p hp) else i0
  have hc : ∀ p ∈ S, 1 - (0.01 : ℝ) ≤ acceptance (D (c p)) p.1 p.2 := by
    intro p hp
    simp only [c, dif_pos hp]
    exact Classical.choose_spec (hchoose p hp)
  have hkle : (k : ℝ) ≤ 2 ^ d := by exact_mod_cast hk
  obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := Finset.univ) (f := c) (b := (2 : ℝ) ^ (-(d : ℝ)) * S.card)
    (fun _ _ => Finset.mem_univ _) ⟨i0, Finset.mem_univ _⟩ (by
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rpow_neg_nat, ← mul_assoc]
      have h2 : (0 : ℝ) < 2 ^ d := by positivity
      have : (k : ℝ) * ((2 : ℝ) ^ d)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h2]; exact hkle
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card])
  let W := D i
  let F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool := fun x y =>
    decide (liftedFn (r * r) x y ≠ none ∧ (0.99 : ℝ) ≤ acceptance W x y)
  have hsound : ∀ x y, liftedFn (r * r) x y = some false → F' x y = false := by
    intro x y hxy
    have := h0 x y hxy i
    simp only [F', decide_eq_false_iff_not, not_and, not_le]
    intro _; change acceptance W x y ≤ 0.01 at this; linarith
  have hdense : (2 : ℝ) ^ (-(d : ℝ)) * (S.card : ℝ) ≤
      ((S.filter (fun p => F' p.1 p.2 = true)).card : ℝ) := by
    refine hi.trans ?_
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have := hc p hp.1
      rw [hp.2] at this
      simp only [F', decide_eq_true_eq]
      refine ⟨by rw [hSv p hp.1]; simp, by linarith⟩)
  -- error probabilities on valid inputs
  have hvalid : ∀ p ∈ ValidSet (r * r), (F' p.1 p.2 = true → 0.99 ≤ acceptance W p.1 p.2) ∧
      (F' p.1 p.2 = false → acceptance W p.1 p.2 ≤ 0.01) := by
    intro p hp
    have hp' : liftedFn (r * r) p.1 p.2 ≠ none := hp
    constructor
    · intro hF; simp only [F', decide_eq_true_eq] at hF; exact hF.2
    · intro hF
      simp only [F', decide_eq_false_iff_not, not_and, not_le] at hF
      have hlt := hF hp'
      rcases hgap p.1 p.2 hp' i with h | h
      · exact h.2
      · exfalso; norm_num at h; linarith [h.1]
  have hA : GoodApprox d F' (ValidSet (r * r)) 0.01 := by
    apply goodApprox_of_random W d (hdep i) F' (ValidSet (r * r)) 0.01
    intro p hp
    obtain ⟨ht, hf⟩ := hvalid p hp
    cases hb : F' p.1 p.2
    · rw [err_false]; exact hf hb
    · rw [err_true]; linarith [ht hb]
  have hd2' : 2 ≤ d := by omega
  obtain ⟨hmdep, hmaj⟩ := majority_amplification _ _ W d hd2' (hdep i)
  have hB : GoodApprox (2 * d ^ 2) F' (ValidSet (r * r)) (0.01 * (2 : ℝ) ^ (-(d : ℝ))) := by
    apply goodApprox_of_random (majorityLaw W d) (2 * d ^ 2) hmdep F' (ValidSet (r * r))
    intro p hp
    obtain ⟨ht, hf⟩ := hvalid p hp
    cases hb : F' p.1 p.2
    · rw [err_false]; exact (hmaj p.1 p.2).2 (hf hb)
    · rw [err_true]; linarith [(hmaj p.1 p.2).1 (ht hb)]
  exact core_lower_bound r d hr hev hd1 hd2 F' hsound hdense hA hB

end GlueLB

theorem solution :
    ∃ n₀ : ℕ, ∀ n : ℕ, Admissible n → n₀ ≤ n → ∀ d : ℕ,
      (d : ℝ) ≤ (0.01 : ℝ) * Real.sqrt (n : ℝ) →
      ¬ NBPPProtocolErr (0.01 : ℝ) (liftedFn n) d := by
  refine ⟨10 ^ 8, ?_⟩
  rintro n ⟨s, hs, rfl⟩ hn d hd hP
  have hnr : 4 * s ^ 2 = (2 * s) * (2 * s) := by ring
  have hr : 10 ^ 4 ≤ 2 * s := by nlinarith
  have hsq : Real.sqrt ((4 * s ^ 2 : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) := by
    rw [hnr]; push_cast; rw [Real.sqrt_mul_self (by positivity)]
  rw [hsq] at hd
  rw [hnr] at hP
  have hP' := GlueAux.nbpp_mono 0.01 _ d (max d 24) (le_max_left _ _) hP
  have hrr : (10 ^ 4 : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast hr
  refine GlueLB.main_r (2 * s) (max d 24) hr ⟨s, by ring⟩ (le_max_right _ _) ?_ hP'
  rcases le_total d 24 with h | h
  · rw [max_eq_right h]; push_cast at hrr ⊢; linarith
  · rw [max_eq_left h]; linarith
