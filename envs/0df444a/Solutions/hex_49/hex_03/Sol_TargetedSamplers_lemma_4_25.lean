-- Prove2me | solution 1 for TargetedSamplers.lemma_4_25
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:01:18.000655+00:00
-- url     : https://prove2.me/submissions/77aa8054-b248-4553-be1b-82ff29f5a455

import Mathlib
import Definitions.hex_77.hex_2a.Def_TargetedSamplers_origLayer

set_option autoImplicit false

namespace BitonicCore

/-- cyclic-interval 0-1 block of length N (local coordinates) -/
def CI (x : ℕ → Bool) (N : ℕ) : Prop :=
  ∃ a w, a < N ∧ w ≤ N ∧ ∀ i < N, x i = decide ((i + N - a) % N < w)

lemma CI_of_asc_desc (x : ℕ → Bool) (m : ℕ) (hm : 0 < m)
    (h1 : ∀ i i', i ≤ i' → i' < m → x i ≤ x i')
    (h2 : ∀ i i', i ≤ i' → i' < m → x (m + i') ≤ x (m + i)) : CI x (2 * m) := by
  classical
  -- a = first true in [0,m)
  obtain ⟨a, ha, hxa⟩ : ∃ a ≤ m, ∀ i < m, (x i = true ↔ a ≤ i) := by
    by_cases h : ∃ i, i < m ∧ x i = true
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun i hi => ⟨fun hx => Nat.find_min' h ⟨hi, hx⟩,
        fun hle => ?_⟩⟩
      have := h1 _ _ hle hi
      rw [(Nat.find_spec h).2] at this
      cases hxi : x i
      · rw [hxi] at this; exact absurd this (by decide)
      · rfl
    · push Not at h
      exact ⟨m, le_rfl, fun i hi => ⟨fun hx => absurd hx (by simp [h i hi]), fun hle => by omega⟩⟩
  obtain ⟨c, hc, hxc⟩ : ∃ c ≤ m, ∀ i < m, (x (m + i) = true ↔ i < c) := by
    by_cases h : ∃ i, i < m ∧ x (m + i) = false
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun i hi => ⟨fun hx => ?_, fun hlt => ?_⟩⟩
      · by_contra hge; push Not at hge
        have := h2 _ _ hge hi
        rw [(Nat.find_spec h).2, hx] at this
        exact absurd this (by decide)
      · by_contra hf
        simp only [Bool.not_eq_true] at hf
        exact Nat.find_min h hlt ⟨hi, hf⟩
    · push Not at h
      exact ⟨m, le_rfl, fun i hi => ⟨fun _ => hi, fun _ => by simpa using h i hi⟩⟩
  refine ⟨a, m + c - a, by omega, by omega, fun i hi => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  by_cases hia : i < a
  · have hmod : (i + 2 * m - a) % (2 * m) = i + 2 * m - a := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : x i = false := by
      cases hx : x i
      · rfl
      · exact absurd ((hxa i (by omega)).mp hx) (by omega)
    simp only [this, Bool.false_eq_true, false_iff]; omega
  · have hmod : (i + 2 * m - a) % (2 * m) = i - a := by
      rw [show i + 2 * m - a = (i - a) + 2 * m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases him : i < m
    · rw [hxa i him]; omega
    · have := hxc (i - m) (by omega)
      rw [show m + (i - m) = i by omega] at this
      rw [this]; omega

lemma mod_fold (i m a : ℕ) (hm : 0 < m) (ha : a < 2 * m) :
    (i + 2 * m - a) % m = (i + m - a % m) % m := by
  have hd := Nat.mod_add_div a m
  have hdl : a / m < 2 := Nat.div_lt_of_lt_mul (by linarith)
  have hmlt := Nat.mod_lt a hm
  rcases Nat.lt_or_ge (a / m) 1 with h0 | h1
  · have h' : a / m = 0 := Nat.lt_one_iff.mp h0
    rw [h', mul_zero, add_zero] at hd
    rw [show i + 2 * m - a = (i + m - a % m) + m by omega, Nat.add_mod_right]
  · have h' : a / m = 1 := le_antisymm (Nat.lt_succ_iff.mp hdl) h1
    rw [h', mul_one] at hd
    rw [show i + 2 * m - a = i + m - a % m by omega]

/-- half-cleaner on a cyclic interval -/
lemma half_cleaner (x : ℕ → Bool) (m : ℕ) (hm : 0 < m) (hx : CI x (2 * m)) :
    CI (fun i => x i && x (i + m)) m ∧ CI (fun i => x i || x (i + m)) m ∧
      ((∀ i < m, (x i && x (i + m)) = false) ∨ (∀ i < m, (x i || x (i + m)) = true)) := by
  obtain ⟨a, w, ha, hw, hxe⟩ := hx
  have key : ∀ i < m, ((x i && x (i + m)) = decide ((i + m - a % m) % m + m < w)) ∧
      ((x i || x (i + m)) = decide ((i + m - a % m) % m < w)) := by
    intro i hi
    set r := (i + 2 * m - a) % (2 * m) with hr
    have hr2m : r < 2 * m := Nat.mod_lt _ (by omega)
    have e1 : x i = decide (r < w) := hxe i (by omega)
    have e2 : x (i + m) = decide ((r + m) % (2 * m) < w) := by
      rw [hxe (i + m) (by omega)]
      congr 2
      rw [show i + m + 2 * m - a = (i + 2 * m - a) + m by omega, Nat.add_mod,
        Nat.mod_eq_of_lt (show m < 2 * m by omega)]
    have e3 : (i + m - a % m) % m = r % m := by
      rw [hr, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)]
      exact (mod_fold i m a hm ha).symm
    rw [e1, e2, e3]
    rcases Nat.lt_or_ge r m with hrm | hrm
    · have f1 : (r + m) % (2 * m) = r + m := Nat.mod_eq_of_lt (by omega)
      have f2 : r % m = r := Nat.mod_eq_of_lt hrm
      rw [f1, f2]
      constructor <;> (rw [Bool.eq_iff_iff]; simp; omega)
    · have f1 : (r + m) % (2 * m) = r - m := by
        rw [show r + m = (r - m) + 2 * m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have f2 : r % m = r - m := by
        rw [Nat.mod_eq_sub_mod hrm]; exact Nat.mod_eq_of_lt (by omega)
      rw [f1, f2]
      constructor <;> (rw [Bool.eq_iff_iff]; simp; omega)
  have ham : a % m < m := Nat.mod_lt a hm
  refine ⟨⟨a % m, w - m, ham, by omega, fun i hi => ?_⟩, ⟨a % m, min w m, ham, by omega,
    fun i hi => ?_⟩, ?_⟩
  · dsimp only; rw [(key i hi).1, Bool.eq_iff_iff]; simp; omega
  · dsimp only; rw [(key i hi).2, Bool.eq_iff_iff]
    have := Nat.mod_lt (i + m - a % m) hm
    simp; omega
  · rcases le_or_gt w m with hwm | hwm
    · left; intro i hi; rw [(key i hi).1]; simp; omega
    · right; intro i hi; rw [(key i hi).2]
      have := Nat.mod_lt (i + m - a % m) hm
      simp; omega

end BitonicCore

namespace BitonicCore
lemma tb1 (t : ℕ) (ht : 0 < t) : Nat.testBit 1 t = false :=
  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))

lemma xor_one_eq (a : ℕ) : a ^^^ 1 = if a % 2 = 0 then a + 1 else a - 1 := by
  have ha : a = 2 ^ 1 * (a / 2) + a % 2 := by have := Nat.div_add_mod a 2; omega
  have hb : a % 2 < 2 ^ 1 := by have := Nat.mod_lt a (show 2 > 0 by norm_num); simpa using this
  split_ifs with h
  · have e : a + 1 = 2 ^ 1 * (a / 2) + 1 := by omega
    rw [e]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_xor]
    conv_lhs => rw [ha]
    rw [Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ (by norm_num), h]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; simp
    · have : ¬ t < 1 := by omega
      simp [this, tb1 t ht]
  · have h1 : a % 2 = 1 := by omega
    have e : a - 1 = 2 ^ 1 * (a / 2) + 0 := by omega
    rw [e]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_xor]
    conv_lhs => rw [ha]
    rw [Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ (by norm_num), h1]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; simp
    · have : ¬ t < 1 := by omega
      simp [this, tb1 t ht]

lemma xor_pow (g j : ℕ) : g ^^^ 2 ^ j = if (g / 2 ^ j) % 2 = 0 then g + 2 ^ j else g - 2 ^ j := by
  have hP : 0 < 2 ^ j := by positivity
  have hg : g = 2 ^ j * (g / 2 ^ j) + g % 2 ^ j := (Nat.div_add_mod g (2 ^ j)).symm
  have hb : g % 2 ^ j < 2 ^ j := Nat.mod_lt _ hP
  have hx : g ^^^ 2 ^ j = 2 ^ j * ((g / 2 ^ j) ^^^ 1) + g % 2 ^ j := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_xor]
    conv_lhs => rw [hg]
    rw [Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow]
    by_cases ht : t < j
    · simp [ht, show j ≠ t by omega]
    · simp only [ht, if_false, Nat.testBit_xor]
      congr 1
      by_cases hjt : j = t
      · subst hjt; simp
      · rw [tb1 _ (by omega)]; simp [hjt]
  rw [hx, xor_one_eq]
  generalize g / 2 ^ j = a at hg ⊢
  generalize g % 2 ^ j = b at hg hb ⊢
  split_ifs with h
  · rw [mul_add, mul_one]; omega
  · have ha : 1 ≤ a := by omega
    have : 2 ^ j ≤ 2 ^ j * a := Nat.le_mul_of_pos_right _ ha
    rw [Nat.mul_sub_one]; omega

lemma and_pow_eq_zero (g k : ℕ) : g &&& 2 ^ k = 0 ↔ (g / 2 ^ k) % 2 = 0 := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have : 0 < 2 ^ k := by positivity
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h | h
    · by_contra hc; have : (g / 2 ^ k) % 2 = 1 := by omega
      simp [this] at h
    · omega
  · intro h; simp [h]

lemma lt_xor_iff (g j : ℕ) : g < g ^^^ 2 ^ j ↔ (g / 2 ^ j) % 2 = 0 := by
  rw [xor_pow]
  have hP : 0 < 2 ^ j := by positivity
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by omega⟩
  · simp only [h, iff_false, not_lt]
    exact Nat.sub_le _ _
end BitonicCore

namespace TargetedSamplers.BitonicLib

open BitonicCore

section general
variable {α : Type*} [LinearOrder α]

lemma layer_eq (k j : ℕ) (A : ℕ → α) (g : ℕ) : bitonicLayer k j A g =
    if (g / 2 ^ j) % 2 = 0 then
      (if (g / 2 ^ k) % 2 = 0 then min (A g) (A (g + 2 ^ j)) else max (A g) (A (g + 2 ^ j)))
    else
      (if (g / 2 ^ k) % 2 = 0 then max (A g) (A (g - 2 ^ j)) else min (A g) (A (g - 2 ^ j))) := by
  unfold bitonicLayer
  simp only [and_pow_eq_zero, lt_xor_iff]
  rw [xor_pow]
  by_cases h1 : (g / 2 ^ j) % 2 = 0 <;> by_cases h2 : (g / 2 ^ k) % 2 = 0 <;> simp [h1, h2]

lemma layer_map {β : Type*} [LinearOrder β] (f : α → β) (hf : Monotone f) (k j : ℕ) (A : ℕ → α) :
    bitonicLayer k j (f ∘ A) = f ∘ bitonicLayer k j A := by
  funext g; simp only [Function.comp, bitonicLayer]
  split_ifs <;> simp [hf.map_min, hf.map_max]

lemma fold_map {β γ : Type*} (f : α → β) (l : List γ) (F : γ → (ℕ → α) → (ℕ → α))
    (G : γ → (ℕ → β) → (ℕ → β)) (h : ∀ c A, G c (f ∘ A) = f ∘ F c A) :
    ∀ A, l.foldl (fun B c => G c B) (f ∘ A) = f ∘ l.foldl (fun B c => F c B) A := by
  induction l with
  | nil => intro A; rfl
  | cons c l ih => intro A; simp only [List.foldl_cons]; rw [h, ih]

lemma net_map {β : Type*} [LinearOrder β] (f : α → β) (hf : Monotone f) (L : ℕ) (A : ℕ → α) :
    bitonicNet L (f ∘ A) = f ∘ bitonicNet L A := by
  unfold bitonicNet
  apply fold_map
  intro k B
  unfold bitonicStage
  apply fold_map
  intro j B'
  exact layer_map f hf k j B'

lemma layer_perm (L k j : ℕ) (hj : j < L) (hjk : j ≠ k) (B : ℕ → α) :
    ∃ τ : Equiv.Perm (Fin (2 ^ L)), ∀ g : Fin (2 ^ L), bitonicLayer k j B g = B (τ g) := by
  classical
  have hlt : ∀ g : Fin (2 ^ L), (g : ℕ) ^^^ 2 ^ j < 2 ^ L := fun g =>
    Nat.xor_lt_two_pow g.2 (Nat.pow_lt_pow_right (by norm_num) hj)
  let p : Fin (2 ^ L) → Fin (2 ^ L) := fun g => ⟨g ^^^ 2 ^ j, hlt g⟩
  have hpv : ∀ g, ((p g : Fin (2 ^ L)) : ℕ) = (g : ℕ) ^^^ 2 ^ j := fun g => rfl
  have hpp : ∀ g, p (p g) = g := by
    intro g; ext; rw [hpv, hpv, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hval : ∀ g : Fin (2 ^ L), bitonicLayer k j B g = B g ∨ bitonicLayer k j B g = B (p g) := by
    intro g; rw [hpv]; unfold bitonicLayer
    split_ifs
    · exact min_choice _ _
    · exact (max_choice _ _)
    · exact (max_choice _ _)
    · exact min_choice _ _
  have hdir : ∀ g : Fin (2 ^ L), ((p g : ℕ) &&& 2 ^ k) = ((g : ℕ) &&& 2 ^ k) := by
    intro g; rw [hpv, Nat.and_two_pow, Nat.and_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    simp [hjk]
  have hne : ∀ g : Fin (2 ^ L), (g : ℕ) ≠ (p g : ℕ) := by
    intro g h
    have := congrArg (fun x => Nat.testBit x j) h
    simp only [hpv, Nat.testBit_xor, Nat.testBit_two_pow] at this
    simp at this
  have hcons : ∀ g : Fin (2 ^ L), bitonicLayer k j B g = B g ↔ bitonicLayer k j B (p g) = B (p g) := by
    intro g
    have e1 : ((p g : ℕ) ^^^ 2 ^ j) = (g : ℕ) := by
      rw [← hpv]; exact congrArg Fin.val (hpp g)
    have hd := hdir g
    have hn := hne g
    unfold bitonicLayer
    rw [e1, hd, ← hpv]
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hl' : ¬ ((p g : ℕ) < (g : ℕ)) := by omega
      simp only [hl, hl', if_true, if_false]
      split_ifs <;> simp [min_eq_left_iff, max_eq_left_iff, min_eq_right_iff, max_eq_right_iff]
    · have hl' : ¬ ((g : ℕ) < (p g : ℕ)) := by omega
      simp only [hl, hl', if_true, if_false]
      split_ifs <;> simp [min_eq_left_iff, max_eq_left_iff, min_eq_right_iff, max_eq_right_iff]
  let τ : Fin (2 ^ L) → Fin (2 ^ L) := fun g => if bitonicLayer k j B g = B g then g else p g
  have hinv : Function.Involutive τ := by
    intro g
    by_cases h : bitonicLayer k j B g = B g
    · simp only [τ, h, if_true]
    · have h' : ¬ bitonicLayer k j B (p g) = B (p g) := fun h2 => h ((hcons g).mpr h2)
      simp only [τ, h, if_false, h', hpp]
  refine ⟨hinv.toPerm τ, fun g => ?_⟩
  rw [Function.Involutive.coe_toPerm]
  by_cases h : bitonicLayer k j B g = B g
  · simp only [τ, h, if_true]
  · simp only [τ, h, if_false]
    exact (hval g).resolve_left h

lemma fold_perm {γ : Type*} (N : ℕ) (l : List γ) (F : γ → (ℕ → α) → (ℕ → α))
    (hF : ∀ c ∈ l, ∀ B, ∃ τ : Equiv.Perm (Fin N), ∀ g : Fin N, F c B g = B (τ g)) :
    ∀ A, ∃ σ : Equiv.Perm (Fin N), ∀ g : Fin N, l.foldl (fun B c => F c B) A g = A (σ g) := by
  induction l with
  | nil => intro A; exact ⟨1, fun g => rfl⟩
  | cons c l ih =>
    intro A
    obtain ⟨τ, hτ⟩ := hF c (by simp) A
    obtain ⟨σ', hσ'⟩ := ih (fun c' hc' => hF c' (by simp [hc'])) (F c A)
    refine ⟨σ'.trans τ, fun g => ?_⟩
    simp only [List.foldl_cons]
    rw [hσ', hτ]; rfl

lemma net_perm (L : ℕ) (A : ℕ → α) :
    ∃ σ : Equiv.Perm (Fin (2 ^ L)), ∀ g : Fin (2 ^ L), bitonicNet L A g = A (σ g) := by
  unfold bitonicNet
  apply fold_perm
  intro k hk B
  rw [List.mem_range'] at hk
  unfold bitonicStage
  apply fold_perm
  intro j hj B'
  rw [List.mem_reverse, List.mem_range] at hj
  exact layer_perm L k j (by omega) (by omega) B'

end general

section bool

lemma bmin (a b : Bool) : min a b = (a && b) := by cases a <;> cases b <;> rfl
lemma bmax (a b : Bool) : max a b = (a || b) := by cases a <;> cases b <;> rfl

def Sorted (k : ℕ) (B : ℕ → Bool) : Prop :=
  ∀ g h, g ≤ h → g / 2 ^ k = h / 2 ^ k → if (g / 2 ^ k) % 2 = 0 then B g ≤ B h else B h ≤ B g

def AllF (B : ℕ → Bool) (β N : ℕ) : Prop := ∀ i < N, B (β + i) = false
def AllT (B : ℕ → Bool) (β N : ℕ) : Prop := ∀ i < N, B (β + i) = true

def Ord (d : Prop) [Decidable d] (B : ℕ → Bool) (β β' N : ℕ) : Prop :=
  if d then (AllF B β N ∨ AllT B β' N) else (AllT B β N ∨ AllF B β' N)

def Inv (k j : ℕ) (B : ℕ → Bool) : Prop :=
  ∀ t, CI (fun i => B (t * 2 ^ j + i)) (2 ^ j) ∧ ∀ t', t < t' → t / 2 ^ (k - j) = t' / 2 ^ (k - j) →
    Ord ((t / 2 ^ (k - j)) % 2 = 0) B (t * 2 ^ j) (t' * 2 ^ j) (2 ^ j)

lemma CI_congr {x y : ℕ → Bool} {N : ℕ} (h : ∀ i < N, x i = y i) (hx : CI x N) : CI y N := by
  obtain ⟨a, w, ha, hw, he⟩ := hx
  exact ⟨a, w, ha, hw, fun i hi => by rw [← h i hi]; exact he i hi⟩

lemma div_blk (t i j : ℕ) (hi : i < 2 ^ j) : (t * 2 ^ j + i) / 2 ^ j = t := by
  rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero]

lemma div_sup (t i j k : ℕ) (hi : i < 2 ^ j) (hjk : j ≤ k) :
    (t * 2 ^ j + i) / 2 ^ k = t / 2 ^ (k - j) := by
  have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [this, ← Nat.div_div_eq_div_mul, div_blk t i j hi]

lemma layer_lo (k j t i : ℕ) (hjk : j + 1 ≤ k) (hi : i < 2 ^ j) (B : ℕ → Bool) :
    bitonicLayer k j B (t * 2 ^ (j + 1) + i) =
      if (t / 2 ^ (k - (j + 1))) % 2 = 0 then (B (t * 2 ^ (j + 1) + i) && B (t * 2 ^ (j + 1) + i + 2 ^ j))
      else (B (t * 2 ^ (j + 1) + i) || B (t * 2 ^ (j + 1) + i + 2 ^ j)) := by
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have e1 : (t * 2 ^ (j + 1) + i) / 2 ^ j = 2 * t := by
    rw [show t * 2 ^ (j + 1) = (2 * t) * 2 ^ j by rw [hP]; ring]; exact div_blk _ _ _ hi
  have e2 := div_sup t i (j + 1) k (by rw [hP]; omega) hjk
  rw [layer_eq, e1, e2]
  simp [bmin, bmax]

lemma layer_hi (k j t i : ℕ) (hjk : j + 1 ≤ k) (hi : i < 2 ^ j) (B : ℕ → Bool) :
    bitonicLayer k j B (t * 2 ^ (j + 1) + (2 ^ j + i)) =
      if (t / 2 ^ (k - (j + 1))) % 2 = 0 then (B (t * 2 ^ (j + 1) + i) || B (t * 2 ^ (j + 1) + i + 2 ^ j))
      else (B (t * 2 ^ (j + 1) + i) && B (t * 2 ^ (j + 1) + i + 2 ^ j)) := by
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have e1 : (t * 2 ^ (j + 1) + (2 ^ j + i)) / 2 ^ j = 2 * t + 1 := by
    rw [show t * 2 ^ (j + 1) + (2 ^ j + i) = (2 * t + 1) * 2 ^ j + i by rw [hP]; ring]
    exact div_blk _ _ _ hi
  have e2 := div_sup t (2 ^ j + i) (j + 1) k (by rw [hP]; omega) hjk
  have e3 : t * 2 ^ (j + 1) + (2 ^ j + i) - 2 ^ j = t * 2 ^ (j + 1) + i := by omega
  have e4 : t * 2 ^ (j + 1) + (2 ^ j + i) = t * 2 ^ (j + 1) + i + 2 ^ j := by ring
  rw [layer_eq, e1, e2, e3]
  have : (2 * t + 1) % 2 ≠ 0 := by omega
  simp only [this, if_false, bmin, bmax]
  rw [e4]
  split_ifs <;> simp [Bool.or_comm, Bool.and_comm]

lemma childval (k j t e i : ℕ) (hjk : j + 1 ≤ k) (he : e < 2) (hi : i < 2 ^ j) (B : ℕ → Bool) :
    bitonicLayer k j B (t * 2 ^ (j + 1) + e * 2 ^ j + i) =
      if (((t / 2 ^ (k - (j + 1))) % 2 = 0) ↔ e = 0) then
        (B (t * 2 ^ (j + 1) + i) && B (t * 2 ^ (j + 1) + i + 2 ^ j))
      else (B (t * 2 ^ (j + 1) + i) || B (t * 2 ^ (j + 1) + i + 2 ^ j)) := by
  interval_cases e
  · simp only [zero_mul, add_zero, layer_lo k j t i hjk hi B]
    by_cases hd : (t / 2 ^ (k - (j + 1))) % 2 = 0 <;> simp [hd]
  · rw [one_mul, add_assoc, layer_hi k j t i hjk hi B]
    by_cases hd : (t / 2 ^ (k - (j + 1))) % 2 = 0 <;> simp [hd]

lemma inv_step (k j : ℕ) (hjk : j + 1 ≤ k) (B : ℕ → Bool) (h : Inv k (j + 1) B) :
    Inv k j (bitonicLayer k j B) := by
  have hP : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ j := by positivity
  -- local parent sequences
  have HC : ∀ t, let x := fun i => B (t * 2 ^ (j + 1) + i)
      CI (fun i => x i && x (i + 2 ^ j)) (2 ^ j) ∧ CI (fun i => x i || x (i + 2 ^ j)) (2 ^ j) ∧
      ((∀ i < 2 ^ j, (x i && x (i + 2 ^ j)) = false) ∨ (∀ i < 2 ^ j, (x i || x (i + 2 ^ j)) = true)) := by
    intro t x
    have hx : CI x (2 * 2 ^ j) := hP ▸ (h t).1
    exact half_cleaner x (2 ^ j) hpos hx
  have hpos2 : ∀ u, u * 2 ^ j = (u / 2) * 2 ^ (j + 1) + (u % 2) * 2 ^ j := by
    intro u
    have := Nat.div_add_mod u 2
    rw [hP]
    calc u * 2 ^ j = (2 * (u / 2) + u % 2) * 2 ^ j := by rw [this]
      _ = _ := by ring
  have hsup : ∀ u, u / 2 ^ (k - j) = (u / 2) / 2 ^ (k - (j + 1)) := by
    intro u
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    congr 2; omega
  have cv : ∀ u i, i < 2 ^ j → bitonicLayer k j B (u * 2 ^ j + i) =
      if ((((u / 2) / 2 ^ (k - (j + 1))) % 2 = 0) ↔ u % 2 = 0) then
        (B ((u / 2) * 2 ^ (j + 1) + i) && B ((u / 2) * 2 ^ (j + 1) + i + 2 ^ j))
      else (B ((u / 2) * 2 ^ (j + 1) + i) || B ((u / 2) * 2 ^ (j + 1) + i + 2 ^ j)) := by
    intro u i hi
    rw [hpos2 u]
    exact childval k j (u / 2) (u % 2) i hjk (Nat.mod_lt _ (by norm_num)) hi B
  intro u
  obtain ⟨hlo, hhi, hord⟩ := HC (u / 2)
  refine ⟨?_, ?_⟩
  · by_cases hc : ((((u / 2) / 2 ^ (k - (j + 1))) % 2 = 0) ↔ u % 2 = 0)
    · exact CI_congr (fun i hi => by beta_reduce; rw [cv u i hi, if_pos hc, add_assoc]) hlo
    · exact CI_congr (fun i hi => by beta_reduce; rw [cv u i hi, if_neg hc, add_assoc]) hhi
  · intro u' hlt hs
    rw [hsup u, hsup u'] at hs
    rw [hsup u]
    set d := ((u / 2) / 2 ^ (k - (j + 1))) % 2 = 0 with hd
    have hd' : d ↔ (((u' / 2) / 2 ^ (k - (j + 1))) % 2 = 0) := by rw [hd, hs]
    rcases Nat.lt_or_ge (u / 2) (u' / 2) with htt | htt
    · -- different parents
      have hpar := (h (u / 2)).2 (u' / 2) htt (by rw [hs])
      unfold Ord at hpar ⊢
      have hv : ∀ w i, i < 2 ^ j → (AllF B ((w / 2) * 2 ^ (j + 1)) (2 ^ (j + 1)) →
          bitonicLayer k j B (w * 2 ^ j + i) = false) ∧
          (AllT B ((w / 2) * 2 ^ (j + 1)) (2 ^ (j + 1)) → bitonicLayer k j B (w * 2 ^ j + i) = true) := by
        intro w i hi
        refine ⟨fun hF => ?_, fun hT => ?_⟩
        · rw [cv w i hi, hF i (by omega), add_assoc, hF (i + 2 ^ j) (by omega)]
          split_ifs <;> rfl
        · rw [cv w i hi, hT i (by omega), add_assoc, hT (i + 2 ^ j) (by omega)]
          split_ifs <;> rfl
      split_ifs with hdd
      · rw [if_pos hdd] at hpar
        rcases hpar with hF | hT
        · left; intro i hi; exact (hv u i hi).1 hF
        · right; intro i hi; exact (hv u' i hi).2 hT
      · rw [if_neg hdd] at hpar
        rcases hpar with hT | hF
        · left; intro i hi; exact (hv u i hi).2 hT
        · right; intro i hi; exact (hv u' i hi).1 hF
    · -- siblings
      have heq : u / 2 = u' / 2 := by
        have : u / 2 ≤ u' / 2 := Nat.div_le_div_right hlt.le
        omega
      have he : u % 2 = 0 := by omega
      have he' : u' % 2 = 1 := by omega
      unfold Ord AllF AllT
      have c1 : ∀ i, i < 2 ^ j → bitonicLayer k j B (u * 2 ^ j + i) =
          if d then (B ((u / 2) * 2 ^ (j + 1) + i) && B ((u / 2) * 2 ^ (j + 1) + (i + 2 ^ j)))
          else (B ((u / 2) * 2 ^ (j + 1) + i) || B ((u / 2) * 2 ^ (j + 1) + (i + 2 ^ j))) := by
        intro i hi; rw [cv u i hi]; simp only [he, iff_true, ← add_assoc, hd]
      have c2 : ∀ i, i < 2 ^ j → bitonicLayer k j B (u' * 2 ^ j + i) =
          if d then (B ((u / 2) * 2 ^ (j + 1) + i) || B ((u / 2) * 2 ^ (j + 1) + (i + 2 ^ j)))
          else (B ((u / 2) * 2 ^ (j + 1) + i) && B ((u / 2) * 2 ^ (j + 1) + (i + 2 ^ j))) := by
        intro i hi; rw [cv u' i hi, ← heq]
        simp only [he', show ¬ (1 = 0) from by omega, iff_false, ← add_assoc]
        by_cases hdd : d
        · rw [if_neg (not_not.mpr hdd), if_pos hdd]
        · rw [if_pos hdd, if_neg hdd]
      split_ifs with hdd
      · rcases hord with hF | hT
        · left; intro i hi; rw [c1 i hi, if_pos hdd]; exact hF i hi
        · right; intro i hi; rw [c2 i hi, if_pos hdd]; exact hT i hi
      · rcases hord with hF | hT
        · right; intro i hi; rw [c2 i hi, if_neg hdd]; exact hF i hi
        · left; intro i hi; rw [c1 i hi, if_neg hdd]; exact hT i hi

lemma inv_init (k : ℕ) (hk : 1 ≤ k) (B : ℕ → Bool) (hs : Sorted (k - 1) B) : Inv k k B := by
  have hP : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hm : 0 < 2 ^ (k - 1) := by positivity
  intro t
  refine ⟨?_, fun t' hlt hs' => ?_⟩
  · have hc : CI (fun i => B (t * 2 ^ k + i)) (2 * 2 ^ (k - 1)) := by
      apply CI_of_asc_desc _ _ hm
      · intro i i' hii hi'
        beta_reduce
        have e : t * 2 ^ k = (2 * t) * 2 ^ (k - 1) := by rw [hP]; ring
        have hc1 : (t * 2 ^ k + i) / 2 ^ (k - 1) = 2 * t := by rw [e, div_blk _ _ _ (by omega)]
        have hc2 : (t * 2 ^ k + i') / 2 ^ (k - 1) = 2 * t := by rw [e, div_blk _ _ _ hi']
        have := hs (t * 2 ^ k + i) (t * 2 ^ k + i') (by omega) (by rw [hc1, hc2])
        rw [hc1] at this
        simpa using this
      · intro i i' hii hi'
        beta_reduce
        have e : ∀ i, t * 2 ^ k + (2 ^ (k - 1) + i) = (2 * t + 1) * 2 ^ (k - 1) + i := by
          intro i; rw [hP]; ring
        have hc1 : (t * 2 ^ k + (2 ^ (k - 1) + i)) / 2 ^ (k - 1) = 2 * t + 1 := by
          rw [e, div_blk _ _ _ (by omega)]
        have hc2 : (t * 2 ^ k + (2 ^ (k - 1) + i')) / 2 ^ (k - 1) = 2 * t + 1 := by
          rw [e, div_blk _ _ _ hi']
        have := hs _ _ (by omega : t * 2 ^ k + (2 ^ (k - 1) + i) ≤ t * 2 ^ k + (2 ^ (k - 1) + i'))
          (by rw [hc1, hc2])
        have h2 : (2 * t + 1) % 2 ≠ 0 := by omega
        rw [hc1, if_neg h2] at this
        exact this
    rwa [← hP] at hc
  · simp at hs'; omega

lemma inv_final (k : ℕ) (B : ℕ → Bool) (h : Inv k 0 B) : Sorted k B := by
  intro g g' hle hs
  rcases Nat.lt_or_ge g g' with hlt | hge
  · have := (h g).2 g' hlt (by simpa using hs)
    simp only [Nat.sub_zero, pow_zero, mul_one] at this
    unfold Ord AllF AllT at this
    split_ifs with hd
    · rw [if_pos hd] at this
      rcases this with hF | hT
      · rw [show B g = false by simpa using hF 0 (by norm_num)]; exact Bool.false_le _
      · rw [show B g' = true by simpa using hT 0 (by norm_num)]; exact Bool.le_true _
    · rw [if_neg hd] at this
      rcases this with hT | hF
      · rw [show B g = true by simpa using hT 0 (by norm_num)]; exact Bool.le_true _
      · rw [show B g' = false by simpa using hF 0 (by norm_num)]; exact Bool.false_le _
  · have : g = g' := le_antisymm hle hge
    subst this; split_ifs <;> exact le_refl _

lemma fold_inv (k : ℕ) : ∀ j, j ≤ k → ∀ B, Inv k j B →
    Inv k 0 ((List.range j).reverse.foldl (fun B j => bitonicLayer k j B) B) := by
  intro j
  induction j with
  | zero => intro _ B h; simpa using h
  | succ j ih =>
    intro hj B h
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.foldl_cons]
    exact ih (by omega) _ (inv_step k j hj B h)

lemma stage_sorted (k : ℕ) (hk : 1 ≤ k) (B : ℕ → Bool) (hs : Sorted (k - 1) B) :
    Sorted k (bitonicStage k B) :=
  inv_final k _ (fold_inv k k le_rfl B (inv_init k hk B hs))

lemma net_sorted (s : ℕ) (B : ℕ → Bool) : Sorted s (bitonicNet s B) := by
  induction s with
  | zero =>
    intro g g' hle hs
    simp only [pow_zero, Nat.div_one] at hs
    subst hs; simp [bitonicNet]
  | succ s ih =>
    unfold bitonicNet
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have := stage_sorted (1 + s) (by omega) _ (by simpa [bitonicNet] using ih)
    have e : 1 + s = s + 1 := add_comm 1 s
    rw [e] at this
    simpa only [one_mul, e] using this

lemma bool_sorted (L : ℕ) (B : ℕ → Bool) (g h : ℕ) (hgh : g ≤ h) (hh : h < 2 ^ L) :
    bitonicNet L B g ≤ bitonicNet L B h := by
  have := net_sorted L B g h hgh (by rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hh])
  rw [Nat.div_eq_of_lt (by omega)] at this
  simpa using this

end bool

end TargetedSamplers.BitonicLib

open TargetedSamplers in
theorem prop424 {α : Type*} [LinearOrder α] (L : ℕ) (A : ℕ → α) :
    (∀ g h : ℕ, g ≤ h → h < 2 ^ L → bitonicNet L A g ≤ bitonicNet L A h) ∧
    ∃ σ : Equiv.Perm (Fin (2 ^ L)), ∀ g : Fin (2 ^ L), bitonicNet L A g = A (σ g) := by
  refine ⟨fun g h hgh hh => ?_, BitonicLib.net_perm L A⟩
  by_contra hc
  push Not at hc
  let f : α → Bool := fun v => decide (bitonicNet L A g ≤ v)
  have hf : Monotone f := by
    intro a b hab
    by_cases ha : bitonicNet L A g ≤ a
    · have hb : bitonicNet L A g ≤ b := ha.trans hab
      simp [f, ha, hb]
    · simp [f, ha]
  have := BitonicLib.bool_sorted L (f ∘ A) g h hgh hh
  rw [BitonicLib.net_map f hf] at this
  simp only [Function.comp, f, le_refl, decide_true] at this
  have h2 : ¬ (bitonicNet L A g ≤ bitonicNet L A h) := not_le.mpr hc
  simp only [h2, decide_false] at this
  exact absurd this (by decide)

namespace TargetedSamplers.L425Lib

open TargetedSamplers TargetedSamplers.LayeredCircuit

lemma downset_card (N v c : ℕ) (F : Fin N → ℕ) (hF : ∀ p q : Fin N, p ≤ q → F p ≤ F q)
    (hc : (Finset.univ.filter (fun p => F p < v)).card = c) :
    ∀ p : Fin N, (F p < v ↔ (p : ℕ) < c) := by
  intro p
  constructor
  · intro hFp
    have hsub : Finset.Iic p ⊆ Finset.univ.filter (fun p => F p < v) := by
      intro q hq
      simp only [Finset.mem_Iic] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hF q p hq) hFp
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro hpc; by_contra hFp; push Not at hFp
    have hsub : Finset.univ.filter (fun p => F p < v) ⊆ Finset.Iio p := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_Iio]
      by_contra hqp; push Not at hqp
      have := hF p q hqp; omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega

lemma card_fin_lt (T v : ℕ) (hv : v ≤ T) :
    (Finset.univ.filter (fun v' : Fin T => (v' : ℕ) < v)).card = v := by
  have : (Finset.univ.filter (fun v' : Fin T => (v' : ℕ) < v)).map Fin.valEmbedding =
      Finset.range v := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

lemma pair_eq (j : ℕ) : j = 2 * (j / 2) + (decide (j % 2 = 1)).toNat := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

end TargetedSamplers.L425Lib

open TargetedSamplers TargetedSamplers.LayeredCircuit in
theorem solution {n : ℕ} (c : LayeredCircuit n) (hc : c.WellFormed)
    (hw : ∃ e : ℕ, c.width = 2 ^ e) (x : Fin n → Bool) :
    ∀ i : ℕ, 1 ≤ i → i ≤ c.depth + 1 → ∀ (g : Fin c.width) (b : Bool),
      c.origLayer x i (2 * g + b.toNat) = c.value x i g := by
  obtain ⟨e, he⟩ := hw
  have hdiv : ∀ (g : ℕ) (b : Bool), (2 * g + b.toNat) / 2 = g := by
    intro g b; cases b <;> simp <;> omega
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _ g b
    show (if h : (2 * (g : ℕ) + b.toNat) / 2 < c.width then c.value x 1 ⟨_, h⟩ else false) = _
    rw [dif_pos (by rw [hdiv]; exact g.2)]
    congr 1; exact Fin.ext (hdiv g b)
  | succ i hi ih =>
    intro hi2 g' b
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have ih' := ih (by omega)
    set N := 2 ^ (e + 1) with hN
    have hNT : N = 2 * c.width := by rw [hN, he, pow_succ]; ring
    have hlog : Nat.log 2 (2 * c.width) = e + 1 := by
      rw [he, ← pow_succ', Nat.log_pow (by norm_num)]
    set P := c.origLayer x (i' + 1) with hP
    set Q := c.translationLayer (i' + 1) P with hQ
    set R := bitonicNet (e + 1) Q with hR
    have hL : c.origLayer x (i' + 1 + 1) (2 * g' + b.toNat) =
        !((ofLex (R (2 * g'))).2 && (ofLex (R (2 * g' + 1))).2) := by
      show (!((ofLex (bitonicNet (Nat.log 2 (2 * c.width)) Q (2 * ((2 * (g' : ℕ) + b.toNat) / 2)))).2 &&
        (ofLex (bitonicNet (Nat.log 2 (2 * c.width)) Q (2 * ((2 * (g' : ℕ) + b.toNat) / 2) + 1))).2)) = _
      rw [hlog, hdiv]
    rw [hL]
    obtain ⟨hsort, σ, hσ⟩ := prop424 (e + 1) Q
    have hwpos : 0 < c.width := by rw [he]; positivity
    let ed : ℕ → Fin c.width × Bool := fun j => (⟨(j / 2) % c.width, Nat.mod_lt _ hwpos⟩,
      decide (j % 2 = 1))
    have ed_val : ∀ j, j < N → (((ed j).1 : Fin c.width) : ℕ) = j / 2 := by
      intro j hj; show (j / 2) % c.width = j / 2; exact Nat.mod_eq_of_lt (by omega)
    have ed_pair : ∀ j, j < N → 2 * (((ed j).1 : Fin c.width) : ℕ) + (ed j).2.toNat = j := by
      intro j hj; rw [ed_val j hj]; exact (L425Lib.pair_eq j).symm
    have ed_inv : ∀ e' : Fin c.width × Bool, ed (2 * (e'.1 : ℕ) + e'.2.toNat) = e' := by
      intro e'
      ext
      · show ((2 * (e'.1 : ℕ) + e'.2.toNat) / 2) % c.width = e'.1
        rw [hdiv, Nat.mod_eq_of_lt e'.1.2]
      · show decide ((2 * (e'.1 : ℕ) + e'.2.toNat) % 2 = 1) = e'.2
        cases e'.2 <;> simp
    have hQj : ∀ j : Fin N, Q j = toLex ((c.out (i' + 1) (ed j).1 (ed j).2).val, P j) := by
      intro j
      rw [hQ]; unfold translationLayer
      rw [dif_pos (by omega)]
      congr 3
      congr 1
      exact Fin.ext (ed_val j j.2).symm
    let F : Fin N → ℕ := fun p => (ofLex (R p)).1
    have hFmono : ∀ p q : Fin N, p ≤ q → F p ≤ F q := by
      intro p q hpq
      have := hsort p q hpq q.2
      rcases Prod.Lex.le_iff.mp this with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hFσ : ∀ p : Fin N, F p = (c.out (i' + 1) (ed (σ p)).1 (ed (σ p)).2).val := by
      intro p
      show (ofLex (bitonicNet (e + 1) Q p)).1 = _
      rw [hσ p, hQj]; rfl
    have hNlt : ∀ e' : Fin c.width × Bool, 2 * (e'.1 : ℕ) + e'.2.toNat < N := by
      intro e'; have := e'.1.2; cases e'.2 <;> simp <;> omega
    -- counting
    have hcount : ∀ v, v ≤ c.width → (Finset.univ.filter (fun p : Fin N => F p < v)).card = 2 * v := by
      intro v hv
      classical
      have s1 : (Finset.univ.filter (fun p : Fin N => F p < v)).card =
          (Finset.univ.filter (fun e' : Fin c.width × Bool => (c.out (i' + 1) e'.1 e'.2 : ℕ) < v)).card := by
        apply Finset.card_nbij' (fun p => ed (σ p))
          (fun e' => σ.symm ⟨2 * (e'.1 : ℕ) + e'.2.toNat, hNlt e'⟩)
        · intro p hp
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
          rw [← hFσ]; exact hp
        · intro e' he'
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he' ⊢
          rw [hFσ, Equiv.apply_symm_apply]
          show (c.out (i' + 1) (ed (2 * (e'.1 : ℕ) + e'.2.toNat)).1
            (ed (2 * (e'.1 : ℕ) + e'.2.toNat)).2 : ℕ) < v
          rw [ed_inv]; exact he'
        · intro p _
          apply σ.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (ed_pair _ (σ p).2)
        · intro e' _
          show ed (σ (σ.symm ⟨2 * (e'.1 : ℕ) + e'.2.toNat, hNlt e'⟩)) = e'
          rw [Equiv.apply_symm_apply]
          exact ed_inv e'
      rw [s1]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e' : Fin c.width × Bool => c.out (i' + 1) e'.1 e'.2)
        (t := Finset.univ.filter (fun v' : Fin c.width => (v' : ℕ) < v))]
      · have hfib : ∀ v' ∈ Finset.univ.filter (fun v' : Fin c.width => (v' : ℕ) < v),
            ((Finset.univ.filter (fun e' : Fin c.width × Bool => (c.out (i' + 1) e'.1 e'.2 : ℕ) < v)).filter
              (fun e' => c.out (i' + 1) e'.1 e'.2 = v')).card = 2 := by
          intro v' hv'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
          rw [Finset.filter_filter]
          have : (Finset.univ.filter (fun e' : Fin c.width × Bool =>
              (c.out (i' + 1) e'.1 e'.2 : ℕ) < v ∧ c.out (i' + 1) e'.1 e'.2 = v')) =
              Finset.univ.filter (fun e' : Fin c.width × Bool => c.out (i' + 1) e'.1 e'.2 = v') := by
            ext e''; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨by rw [h]; exact hv', h⟩
          rw [this]
          exact hc.2.1 (i' + 1) (by omega) (by omega) v'
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, L425Lib.card_fin_lt c.width v hv]
        ring
      · intro e' he'
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he' ⊢
        exact he'
    have hFval : ∀ p : Fin N, F p = (p : ℕ) / 2 := by
      intro p
      have hp2 : (p : ℕ) / 2 < c.width := by omega
      have a1 := L425Lib.downset_card N ((p : ℕ) / 2 + 1) _ F hFmono (hcount _ (by omega)) p
      have a2 := L425Lib.downset_card N ((p : ℕ) / 2) _ F hFmono (hcount _ (by omega)) p
      have b1 : F p < (p : ℕ) / 2 + 1 := a1.mpr (by omega)
      have b2 : ¬ F p < (p : ℕ) / 2 := fun h => absurd (a2.mp h) (by omega)
      omega
    have hp0 : 2 * (g' : ℕ) < N := by have := g'.2; omega
    have hp1 : 2 * (g' : ℕ) + 1 < N := by have := g'.2; omega
    let p0 : Fin N := ⟨2 * g', hp0⟩
    let p1 : Fin N := ⟨2 * g' + 1, hp1⟩
    have hj : ∀ p : Fin N, F p = g' → c.out (i' + 1) (ed (σ p)).1 (ed (σ p)).2 = g' ∧
        (ofLex (R p)).2 = c.value x (i' + 1) (ed (σ p)).1 := by
      intro p hp
      refine ⟨Fin.ext (by rw [← hFσ]; exact hp), ?_⟩
      show (ofLex (bitonicNet (e + 1) Q p)).2 = _
      rw [hσ p, hQj]
      show P (σ p) = _
      rw [← ih' (ed (σ p)).1 (ed (σ p)).2, ed_pair _ (σ p).2]
    have hF0 : F p0 = g' := by rw [hFval]; show 2 * (g' : ℕ) / 2 = g'; omega
    have hF1 : F p1 = g' := by rw [hFval]; show (2 * (g' : ℕ) + 1) / 2 = g'; omega
    obtain ⟨o0, v0⟩ := hj p0 hF0
    obtain ⟨o1, v1⟩ := hj p1 hF1
    have hRp0 : R (2 * g') = R p0 := rfl
    have hRp1 : R (2 * g' + 1) = R p1 := rfl
    rw [hRp0, hRp1, v0, v1]
    have hne : ed (σ p0) ≠ ed (σ p1) := by
      intro h
      have h1 : ((σ p0 : Fin N) : ℕ) = ((σ p1 : Fin N) : ℕ) := by
        rw [← ed_pair _ (σ p0).2, ← ed_pair _ (σ p1).2, h]
      have : p0 = p1 := σ.injective (Fin.ext h1)
      have := congrArg Fin.val this
      simp [p0, p1] at this
    classical
    have hfib : Finset.univ.filter (fun e' : Fin c.width × Bool => c.out (i' + 1) e'.1 e'.2 = g') =
        {ed (σ p0), ed (σ p1)} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro e' he'
        simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases he' with rfl | rfl
        · exact o0
        · exact o1
      · rw [hc.2.1 (i' + 1) (by omega) (by omega) g', Finset.card_pair hne]
    rw [LayeredCircuit.value]
    have key : (∃ g : Fin c.width, ∃ b : Bool, c.out (i' + 1) g b = g' ∧ c.value x (i' + 1) g = false) ↔
        (c.value x (i' + 1) (ed (σ p0)).1 = false ∨ c.value x (i' + 1) (ed (σ p1)).1 = false) := by
      constructor
      · rintro ⟨g, b', hg, hv⟩
        have : (g, b') ∈ Finset.univ.filter
            (fun e' : Fin c.width × Bool => c.out (i' + 1) e'.1 e'.2 = g') := by
          simp [hg]
        rw [hfib] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · left; rw [← hv]; exact congrArg (c.value x (i' + 1)) (congrArg Prod.fst h).symm
        · right; rw [← hv]; exact congrArg (c.value x (i' + 1)) (congrArg Prod.fst h).symm
      · rintro (h | h)
        · exact ⟨_, _, o0, h⟩
        · exact ⟨_, _, o1, h⟩
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
    rw [key]
