-- Prove2me | solution 2 for CommThresholdPR.StrongConverse.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:43:04.891832+00:00
-- url     : https://prove2.me/submissions/69afe27d-0ddf-4ede-9850-23cf0f8c5e04

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module L42 =====

/-! # CT.L42 — milestone `lemma_4_2` (local name `ct_lemma_4_2`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

/-! ## Deterministic trees: rectangles, locality, decoding -/
section Trees
variable {X Y A B : Type}

theorem l42_mix (t : DecisionTree X Y A B) :
    ∀ x y x' y', (t.run x y).1 = (t.run x' y').1 → (t.run x y').1 = (t.run x y).1 := by
  induction t with
  | leaf a b => intro x y x' y' _; rfl
  | alice f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfx : f x <;> cases hfx' : f x' <;> simp only [hfx, hfx', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · rw [ihl x y x' y' h]
    · rw [ihr x y x' y' h]
  | bob f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfy : f y <;> cases hfy' : f y' <;> simp only [hfy, hfy', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · rw [ihl x y x' y' h]
    · rw [ihr x y x' y' h]

theorem l42_localA (t : DecisionTree X Y A B) :
    ∀ x y y', (t.run x y).1 = (t.run x y').1 → (t.run x y).2.1 = (t.run x y').2.1 := by
  induction t with
  | leaf a b => intro x y y' _; rfl
  | alice f l r ihl ihr =>
    intro x y y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfx : f x <;> simp only [hfx, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> simp at h
    · exact ihl x y y' h
    · exact ihr x y y' h
  | bob f l r ihl ihr =>
    intro x y y' h
    simp only [DecisionTree.run] at h ⊢
    cases hfy : f y <;> cases hfy' : f y' <;> simp only [hfy, hfy', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x y y' h
    · exact ihr x y y' h

theorem l42_localB (t : DecisionTree X Y A B) :
    ∀ x x' y, (t.run x y).1 = (t.run x' y).1 → (t.run x y).2.2 = (t.run x' y).2.2 := by
  induction t with
  | leaf a b => intro x x' y _; rfl
  | alice f l r ihl ihr =>
    intro x x' y h
    simp only [DecisionTree.run] at h ⊢
    cases hfx : f x <;> cases hfx' : f x' <;> simp only [hfx, hfx', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x x' y h
    · exact ihr x x' y h
  | bob f l r ihl ihr =>
    intro x x' y h
    simp only [DecisionTree.run] at h ⊢
    cases hfy : f y <;> simp only [hfy, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> simp at h
    · exact ihl x x' y h
    · exact ihr x x' y h

theorem l42_length (t : DecisionTree X Y A B) :
    ∀ x y, (t.run x y).1.length ≤ t.randomize.height := by
  induction t with
  | leaf a b => intro x y; simp [DecisionTree.run]
  | alice f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height]
    cases hfx : f x <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]
    · have := ihl x y; omega
    · have := ihr x y; omega
  | bob f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height]
    cases hfy : f y <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]
    · have := ihl x y; omega
    · have := ihr x y; omega

theorem l42_sendA_out {C : Type} [Nonempty C] (p : X → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x : X) (y : Y) (h : p x ∈ L) :
    ((DecisionTree.sendAliceList p k L).run x y).2 = ((k (p x)).run x y).2 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendAliceList, DecisionTree.run]
    by_cases hc : p x = c
    · simp [hc]
    · have hm : p x ∈ cs := by simpa [hc] using h
      simp [hc, ih hm]

theorem l42_sendA_tr {C : Type} [Nonempty C] (p : X → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x x' : X) (y y' : Y) (h : p x ∈ L) (h' : p x' ∈ L)
    (heq : ((DecisionTree.sendAliceList p k L).run x y).1 =
      ((DecisionTree.sendAliceList p k L).run x' y').1) :
    p x = p x' ∧ ((k (p x)).run x y).1 = ((k (p x')).run x' y').1 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendAliceList, DecisionTree.run] at heq
    by_cases hc : p x = c <;> by_cases hc' : p x' = c
    · simp [hc, hc'] at heq
      exact ⟨hc.trans hc'.symm, by rw [hc, hc']; exact heq⟩
    · simp [hc, hc'] at heq
    · simp [hc, hc'] at heq
    · have hm : p x ∈ cs := by simpa [hc] using h
      have hm' : p x' ∈ cs := by simpa [hc'] using h'
      simp [hc, hc'] at heq
      exact ih hm hm' heq

theorem l42_sendB_out {C : Type} [Nonempty C] (p : Y → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x : X) (y : Y) (h : p y ∈ L) :
    ((DecisionTree.sendBobList p k L).run x y).2 = ((k (p y)).run x y).2 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendBobList, DecisionTree.run]
    by_cases hc : p y = c
    · simp [hc]
    · have hm : p y ∈ cs := by simpa [hc] using h
      simp [hc, ih hm]

theorem l42_sendB_tr {C : Type} [Nonempty C] (p : Y → C) (k : C → DecisionTree X Y A B)
    (L : List C) (x x' : X) (y y' : Y) (h : p y ∈ L) (h' : p y' ∈ L)
    (heq : ((DecisionTree.sendBobList p k L).run x y).1 =
      ((DecisionTree.sendBobList p k L).run x' y').1) :
    p y = p y' ∧ ((k (p y)).run x y).1 = ((k (p y')).run x' y').1 := by
  induction L with
  | nil => simp at h
  | cons c cs ih =>
    simp only [DecisionTree.sendBobList, DecisionTree.run] at heq
    by_cases hc : p y = c <;> by_cases hc' : p y' = c
    · simp [hc, hc'] at heq
      exact ⟨hc.trans hc'.symm, by rw [hc, hc']; exact heq⟩
    · simp [hc, hc'] at heq
    · simp [hc, hc'] at heq
    · have hm : p y ∈ cs := by simpa [hc] using h
      have hm' : p y' ∈ cs := by simpa [hc'] using h'
      simp [hc, hc'] at heq
      exact ih hm hm' heq

variable {n : ℕ} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem l42_app_out (S : Finset (Fin n)) (t : DecisionTree X Y (Fin n → A) (Fin n → B)) :
    ∀ x y, ((DecisionTree.appendSelected S t).run x y).2 = (t.run x y).2 := by
  induction t with
  | leaf a b =>
    intro x y
    simp only [DecisionTree.appendSelected]
    rw [l42_sendA_out _ _ _ x y (Finset.mem_toList.mpr (Finset.mem_univ _)),
      l42_sendB_out _ _ _ x y (Finset.mem_toList.mpr (Finset.mem_univ _))]
  | alice f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.appendSelected, DecisionTree.run]
    cases f x
    · exact ihl x y
    · exact ihr x y
  | bob f l r ihl ihr =>
    intro x y
    simp only [DecisionTree.appendSelected, DecisionTree.run]
    cases f y
    · exact ihl x y
    · exact ihr x y

theorem l42_app_dec (S : Finset (Fin n)) (t : DecisionTree X Y (Fin n → A) (Fin n → B)) :
    ∀ x y x' y', ((DecisionTree.appendSelected S t).run x y).1 =
        ((DecisionTree.appendSelected S t).run x' y').1 →
      ∀ s ∈ S, (t.run x y).2.1 s = (t.run x' y').2.1 s ∧
        (t.run x y).2.2 s = (t.run x' y').2.2 s := by
  induction t with
  | leaf a b =>
    intro x y x' y' h s hs
    simp only [DecisionTree.appendSelected] at h
    obtain ⟨hA, h2⟩ := l42_sendA_tr _ _ _ x x' y y'
      (Finset.mem_toList.mpr (Finset.mem_univ _)) (Finset.mem_toList.mpr (Finset.mem_univ _)) h
    obtain ⟨hB, _⟩ := l42_sendB_tr _ _ _ x x' y y'
      (Finset.mem_toList.mpr (Finset.mem_univ _)) (Finset.mem_toList.mpr (Finset.mem_univ _)) h2
    exact ⟨congrFun hA ⟨s, hs⟩, congrFun hB ⟨s, hs⟩⟩
  | alice f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.appendSelected, DecisionTree.run] at h ⊢
    cases hfx : f x <;> cases hfx' : f x' <;> simp only [hfx, hfx', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x y x' y' h
    · exact ihr x y x' y' h
  | bob f l r ihl ihr =>
    intro x y x' y' h
    simp only [DecisionTree.appendSelected, DecisionTree.run] at h ⊢
    cases hfy : f y <;> cases hfy' : f y' <;> simp only [hfy, hfy', Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      simp at h
    · exact ihl x y x' y' h
    · exact ihr x y x' y' h

end Trees

theorem l42_pad_inj {h : ℕ} (l l' : List Bool) (hl : l.length ≤ h) (hl' : l'.length ≤ h)
    (heq : (fun j : Fin (h + 1) => l[j.val]?) = (fun j => l'[j.val]?)) : l = l' := by
  apply List.ext_getElem?
  intro m
  by_cases hm : m < h + 1
  · exact congrFun heq ⟨m, hm⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Product form of the repeated input law -/
section Product
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem l42_iidPairs_apply (μ : PMF (X × Y)) :
    ∀ (n : ℕ) (w : Fin n → X × Y), iidPairs μ n w = ∏ j, μ (w j) := by
  classical
  intro n
  induction n with
  | zero =>
    intro w
    simp only [iidPairs, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
    rw [if_pos (funext fun i => Fin.elim0 i)]
  | succ n ih =>
    intro w
    simp only [iidPairs]
    rw [PMF.bind_apply, Fin.prod_univ_castSucc]
    have hmap : ∀ z : Fin n → X × Y,
        (μ.map fun xy => (Fin.snoc z xy : Fin (n + 1) → X × Y)) w =
          if z = Fin.init w then μ (w (Fin.last n)) else 0 := by
      intro z
      rw [PMF.map_apply, tsum_fintype]
      by_cases hz : z = Fin.init w
      · rw [if_pos hz, Finset.sum_eq_single (w (Fin.last n))]
        · rw [if_pos]; subst hz; exact (Fin.snoc_init_self w).symm
        · intro b _ hb
          rw [if_neg]
          intro hw; apply hb; rw [hw]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hz]
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        intro hw; apply hz; rw [hw]; simp
    simp_rw [hmap]
    rw [tsum_fintype, Finset.sum_eq_single (Fin.init w)]
    · rw [if_pos rfl, ih]; rfl
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem l42_inputPower_toReal (μ : PMF (X × Y)) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    (inputPower μ n z).toReal = ∏ j, (μ (z.1 j, z.2 j)).toReal := by
  rw [← ENNReal.toReal_prod]
  congr 1
  unfold inputPower
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j => (z.1 j, z.2 j))]
  · rw [if_pos rfl, l42_iidPairs_apply]
  · intro b _ hb
    rw [if_neg]
    intro hz; apply hb; funext j; rw [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

end Product

/-! ## Abstract factorization criterion for local outputs -/
section Abstract
variable {XS YS X Y A B V : Type} [Fintype XS] [Fintype YS] [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Fintype V]

theorem l42_sum_rect (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (x : X) (y : Y) (P1 : XS → Prop) (P2 : YS → Prop) (hP1 : ∀ xs, P1 xs → ex xs = x)
    (hP2 : ∀ ys, P2 ys → ey ys = y) [DecidablePred P1] [DecidablePred P2] :
    (∑ xs, ∑ ys, if P1 xs ∧ P2 ys then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0) =
      w x y * (∑ xs, if P1 xs then Φ xs else 0) * (∑ ys, if P2 ys then Ψ ys else 0) := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  by_cases h1 : P1 xs <;> by_cases h2 : P2 ys <;> simp [h1, h2, hP1 xs, hP2 ys]
  ring

theorem l42_sum_left (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (x : X) (P1 : XS → Prop) (hP1 : ∀ xs, P1 xs → ex xs = x) [DecidablePred P1] :
    (∑ xs, ∑ ys, if P1 xs then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0) =
      (∑ xs, if P1 xs then Φ xs else 0) * (∑ ys, w x (ey ys) * Ψ ys) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  refine Finset.sum_congr rfl fun ys _ => ?_
  by_cases h1 : P1 xs <;> simp [h1, hP1 xs]
  ring

theorem l42_sum_right (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (y : Y) (P2 : YS → Prop) (hP2 : ∀ ys, P2 ys → ey ys = y) [DecidablePred P2] :
    (∑ xs, ∑ ys, if P2 ys then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0) =
      (∑ ys, if P2 ys then Ψ ys else 0) * (∑ xs, w (ex xs) y * Φ xs) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ys _ => ?_
  refine Finset.sum_congr rfl fun xs _ => ?_
  by_cases h2 : P2 ys <;> simp [h2, hP2 ys]
  ring

theorem l42_prob_eq [DecidableEq V] (Q : PMF (XS × YS)) (g : XS × YS → Record X Y A B V) (fv : XS × YS → V)
    (v : V) (ex : XS → X) (ey : YS → Y) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (hq : ∀ z, (if fv z = v then (Q z).toReal else 0) = w (ex z.1) (ey z.2) * Φ z.1 * Ψ z.2)
    (hgv : ∀ z, (g z).v = fv z)
    (E : Record X Y A B V → Prop) (I : XS → YS → Prop) (hEv : ∀ r, E r → r.v = v)
    (hEI : ∀ z, fv z = v → (E (g z) ↔ I z.1 z.2)) [∀ xs ys, Decidable (I xs ys)] :
    prob (Q.map g) E = ∑ xs, ∑ ys, if I xs ys then w (ex xs) (ey ys) * Φ xs * Ψ ys else 0 := by
  classical
  rw [prob_map, prob_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
  have hz := hq (xs, ys)
  by_cases hE : E (g (xs, ys))
  · have hv : fv (xs, ys) = v := by rw [← hgv]; exact hEv _ hE
    rw [if_pos hE, if_pos ((hEI _ hv).1 hE), ← hz, if_pos hv]
  · rw [if_neg hE]
    by_cases hv : fv (xs, ys) = v
    · rw [if_neg (fun hI => hE ((hEI _ hv).2 hI))]
    · rw [if_neg hv] at hz
      split_ifs <;> simp [← hz]

theorem l42_abstract [DecidableEq V] (Q : PMF (XS × YS)) (ex : XS → X) (ey : YS → Y) (fa : XS × YS → A)
    (fb : XS × YS → B) (fv : XS × YS → V) (v : V) (w : X → Y → ℝ) (Φ : XS → ℝ) (Ψ : YS → ℝ)
    (α : XS → A) (β : YS → B) (hw : ∀ x y, 0 ≤ w x y) (hΦ : ∀ xs, 0 ≤ Φ xs)
    (hΨ : ∀ ys, 0 ≤ Ψ ys)
    (hq : ∀ z, (if fv z = v then (Q z).toReal else 0) = w (ex z.1) (ey z.2) * Φ z.1 * Ψ z.2)
    (ha : ∀ z, fv z = v → fa z = α z.1) (hb : ∀ z, fv z = v → fb z = β z.2) :
    ∀ x y, 0 < prob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
        (fun r => r.x = x ∧ r.y = y ∧ r.v = v) →
      ∀ a b,
        cprob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
            (fun r => r.a = a ∧ r.b = b) (fun r => r.x = x ∧ r.y = y ∧ r.v = v) =
          cprob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
              (fun r => r.a = a) (fun r => r.x = x ∧ r.v = v) *
            cprob (Q.map fun z => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V))
              (fun r => r.b = b) (fun r => r.y = y ∧ r.v = v) := by
  classical
  intro x y hpos a b
  set g := fun z : XS × YS => (⟨ex z.1, ey z.2, fa z, fb z, fv z⟩ : Record X Y A B V) with hg
  have hgv : ∀ z, (g z).v = fv z := fun z => rfl
  have PE := l42_prob_eq Q g fv v ex ey w Φ Ψ hq hgv
  -- the six probabilities
  have hC1 : prob (Q.map g) (fun r => r.x = x ∧ r.y = y ∧ r.v = v) =
      w x y * (∑ xs, if ex xs = x then Φ xs else 0) * (∑ ys, if ey ys = y then Ψ ys else 0) := by
    rw [PE _ (fun xs ys => ex xs = x ∧ ey ys = y) (fun r h => h.2.2)
      (fun z hz => by simp [hg, hz])]
    exact l42_sum_rect ex ey w Φ Ψ x y _ _ (fun _ h => h) (fun _ h => h)
  have hE1 : prob (Q.map g) (fun r => (r.a = a ∧ r.b = b) ∧ (r.x = x ∧ r.y = y ∧ r.v = v)) =
      w x y * (∑ xs, if α xs = a ∧ ex xs = x then Φ xs else 0) *
        (∑ ys, if β ys = b ∧ ey ys = y then Ψ ys else 0) := by
    rw [PE _ (fun xs ys => (α xs = a ∧ ex xs = x) ∧ (β ys = b ∧ ey ys = y))
      (fun r h => h.2.2.2) (fun z hz => by simp [hg, hz, ha z hz, hb z hz]; tauto)]
    exact l42_sum_rect ex ey w Φ Ψ x y _ _ (fun _ h => h.2) (fun _ h => h.2)
  have hC2 : prob (Q.map g) (fun r => r.x = x ∧ r.v = v) =
      (∑ xs, if ex xs = x then Φ xs else 0) * (∑ ys, w x (ey ys) * Ψ ys) := by
    rw [PE _ (fun xs _ => ex xs = x) (fun r h => h.2) (fun z hz => by simp [hg, hz])]
    exact l42_sum_left ex ey w Φ Ψ x _ (fun _ h => h)
  have hE2 : prob (Q.map g) (fun r => r.a = a ∧ (r.x = x ∧ r.v = v)) =
      (∑ xs, if α xs = a ∧ ex xs = x then Φ xs else 0) * (∑ ys, w x (ey ys) * Ψ ys) := by
    rw [PE _ (fun xs _ => α xs = a ∧ ex xs = x) (fun r h => h.2.2)
      (fun z hz => by simp [hg, hz, ha z hz])]
    exact l42_sum_left ex ey w Φ Ψ x _ (fun _ h => h.2)
  have hC3 : prob (Q.map g) (fun r => r.y = y ∧ r.v = v) =
      (∑ ys, if ey ys = y then Ψ ys else 0) * (∑ xs, w (ex xs) y * Φ xs) := by
    rw [PE _ (fun _ ys => ey ys = y) (fun r h => h.2) (fun z hz => by simp [hg, hz])]
    exact l42_sum_right ex ey w Φ Ψ y _ (fun _ h => h)
  have hE3 : prob (Q.map g) (fun r => r.b = b ∧ (r.y = y ∧ r.v = v)) =
      (∑ ys, if β ys = b ∧ ey ys = y then Ψ ys else 0) * (∑ xs, w (ex xs) y * Φ xs) := by
    rw [PE _ (fun _ ys => β ys = b ∧ ey ys = y) (fun r h => h.2.2)
      (fun z hz => by simp [hg, hz, hb z hz])]
    exact l42_sum_right ex ey w Φ Ψ y _ (fun _ h => h.2)
  unfold cprob
  rw [hC1, hE1, hC2, hE2, hC3, hE3]
  rw [hC1] at hpos
  set SA' := ∑ xs, if ex xs = x then Φ xs else 0
  set SB' := ∑ ys, if ey ys = y then Ψ ys else 0
  set T := ∑ ys, w x (ey ys) * Ψ ys
  set U := ∑ xs, w (ex xs) y * Φ xs
  have hSA' : 0 ≤ SA' := Finset.sum_nonneg fun xs _ => by split_ifs <;> simp [hΦ]
  have hSB' : 0 ≤ SB' := Finset.sum_nonneg fun ys _ => by split_ifs <;> simp [hΨ]
  have hwxy : 0 < w x y := by
    rcases (hw x y).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have hSA'p : 0 < SA' := by
    rcases hSA'.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have hSB'p : 0 < SB' := by
    rcases hSB'.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos; simp at hpos
  have hT : w x y * SB' ≤ T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ys _ => ?_
    by_cases h : ey ys = y
    · simp [h]
    · simp only [h, if_false, mul_zero]; exact mul_nonneg (hw _ _) (hΨ _)
  have hU : w x y * SA' ≤ U := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ => ?_
    by_cases h : ex xs = x
    · simp [h]
    · simp only [h, if_false, mul_zero]; exact mul_nonneg (hw _ _) (hΦ _)
  have hTp : 0 < T := lt_of_lt_of_le (mul_pos hwxy hSB'p) hT
  have hUp : 0 < U := lt_of_lt_of_le (mul_pos hwxy hSA'p) hU
  field_simp

end Abstract

/-! ## The extraction: factorization of the conditioned law -/
section Extraction
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] {n : ℕ}

theorem l42_trace_eq_iff (e : Extraction X Y A B n) (z z' : Extraction.Inputs X Y n) :
    e.trace z = e.trace z' ↔
      (e.augmented.run z.1 z.2).1 = (e.augmented.run z'.1 z'.2).1 := by
  constructor
  · intro h
    exact l42_pad_inj _ _ (l42_length _ _ _) (l42_length _ _ _) h
  · intro h
    unfold Extraction.trace
    rw [h]

theorem l42_rect (e : Extraction X Y A B n) (xs xs' : Fin n → X) (ys ys' : Fin n → Y)
    (h : e.trace (xs, ys) = e.trace (xs', ys')) : e.trace (xs, ys') = e.trace (xs, ys) := by
  rw [l42_trace_eq_iff] at h ⊢
  exact l42_mix _ xs ys xs' ys' h

theorem l42_outA_local (e : Extraction X Y A B n) (xs : Fin n → X) (ys ys' : Fin n → Y)
    (h : e.trace (xs, ys) = e.trace (xs, ys')) :
    e.outputA (xs, ys) = e.outputA (xs, ys') := by
  rw [l42_trace_eq_iff] at h
  have := l42_localA e.augmented xs ys ys' h
  unfold Extraction.augmented at this
  rw [l42_app_out, l42_app_out] at this
  exact this

theorem l42_outB_local (e : Extraction X Y A B n) (xs xs' : Fin n → X) (ys : Fin n → Y)
    (h : e.trace (xs, ys) = e.trace (xs', ys)) :
    e.outputB (xs, ys) = e.outputB (xs', ys) := by
  rw [l42_trace_eq_iff] at h
  have := l42_localB e.augmented xs xs' ys h
  unfold Extraction.augmented at this
  rw [l42_app_out, l42_app_out] at this
  exact this

theorem l42_dec (e : Extraction X Y A B n) (z z' : Extraction.Inputs X Y n)
    (h : e.trace z = e.trace z') :
    ∀ s ∈ e.selected, e.outputA z s = e.outputA z' s ∧ e.outputB z s = e.outputB z' s := by
  rw [l42_trace_eq_iff] at h
  exact l42_app_dec e.selected e.tree z.1 z.2 z'.1 z'.2 h

end Extraction

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    ∀ i, localOutputs (e.coordinate i) := by
  classical
  intro i
  obtain ⟨_, hp, _, _, _, _, _, _, hpS, _⟩ := hsetup
  set S := e.selected with hSdef
  set c := prob e.P (e.winsSet S) with hcdef
  have hc : 0 < c := lt_of_lt_of_le hp hpS
  intro x y v
  obtain ⟨px0, sy0, τ⟩ := v
  -- decoders of the selected outputs from the transcript
  let decA : Fin n → A := if h : ∃ z, e.trace z = τ then e.outputA h.choose else
    fun _ => Classical.arbitrary A
  let decB : Fin n → B := if h : ∃ z, e.trace z = τ then e.outputB h.choose else
    fun _ => Classical.arbitrary B
  have hdec : ∀ z, e.trace z = τ → ∀ s ∈ S, e.outputA z s = decA s ∧ e.outputB z s = decB s := by
    intro z hz s hs
    have hex : ∃ z, e.trace z = τ := ⟨z, hz⟩
    simp only [decA, decB, dif_pos hex]
    exact l42_dec e z hex.choose (hz.trans hex.choose_spec.symm) s hs
  -- per-coordinate factors
  let f : Fin n → X → Y → ℝ := fun j x' y' =>
    (e.μ (x', y')).toReal * (if j ∈ S → e.g.accepts x' y' (decA j) (decB j) then 1 else 0)
  have hf0 : ∀ j x' y', 0 ≤ f j x' y' := fun j x' y' =>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  let CA : (Fin n → X) → Prop := fun xs => ∃ ys, e.trace (xs, ys) = τ
  let CB : (Fin n → Y) → Prop := fun ys => ∃ xs, e.trace (xs, ys) = τ
  let Φ : (Fin n → X) → ℝ := fun xs =>
    if (fun j : {j : Fin n // j < i} => xs j) = px0 ∧ CA xs then
      ∏ j, (if h : i < j then f j (xs j) (sy0 ⟨j, h⟩) else 1) else 0
  let Ψ : (Fin n → Y) → ℝ := fun ys =>
    if (fun j : {j : Fin n // i < j} => ys j) = sy0 ∧ CB ys then
      ∏ j, (if h : j < i then f j (px0 ⟨j, h⟩) (ys j) else 1) else 0
  let w : X → Y → ℝ := fun x' y' => c⁻¹ * f i x' y'
  let α : (Fin n → X) → A := fun xs =>
    if h : ∃ ys, e.trace (xs, ys) = τ then e.outputA (xs, h.choose) i else Classical.arbitrary A
  let β : (Fin n → Y) → B := fun ys =>
    if h : ∃ xs, e.trace (xs, ys) = τ then e.outputB (h.choose, ys) i else Classical.arbitrary B
  have hw : ∀ x' y', 0 ≤ w x' y' := fun x' y' => mul_nonneg (inv_nonneg.2 hc.le) (hf0 _ _ _)
  have hΦ : ∀ xs, 0 ≤ Φ xs := fun xs => by
    simp only [Φ]; split_ifs
    · exact Finset.prod_nonneg fun j _ => by split_ifs <;> simp [hf0]
    · exact le_rfl
  have hΨ : ∀ ys, 0 ≤ Ψ ys := fun ys => by
    simp only [Ψ]; split_ifs
    · exact Finset.prod_nonneg fun j _ => by split_ifs <;> simp [hf0]
    · exact le_rfl
  -- key factorization
  have hq : ∀ z : Extraction.Inputs X Y n,
      (if (Extraction.pre z i, Extraction.suf z i, e.trace z) = (px0, sy0, τ) then
        (e.Q z).toReal else 0) = w (z.1 i) (z.2 i) * Φ z.1 * Ψ z.2 := by
    intro z
    obtain ⟨xs, ys⟩ := z
    by_cases hV : (Extraction.pre (xs, ys) i, Extraction.suf (xs, ys) i, e.trace (xs, ys)) =
        (px0, sy0, τ)
    · rw [if_pos hV]
      simp only [Prod.mk.injEq] at hV
      obtain ⟨hpre, hsuf, htr⟩ := hV
      have hCA : CA xs := ⟨ys, htr⟩
      have hCB : CB ys := ⟨xs, htr⟩
      have hpre' : (fun j : {j : Fin n // j < i} => xs j) = px0 := hpre
      have hsuf' : (fun j : {j : Fin n // i < j} => ys j) = sy0 := hsuf
      simp only [Φ, Ψ, if_pos (And.intro hpre' hCA), if_pos (And.intro hsuf' hCB)]
      -- the conditioned mass
      have hQ : (e.Q (xs, ys)).toReal =
          c⁻¹ * ∏ j, f j (xs j) (ys j) := by
        unfold Extraction.Q
        rw [condition_apply_toReal _ _ hc]
        have hP : (e.P (xs, ys)).toReal = ∏ j, (e.μ (xs j, ys j)).toReal :=
          l42_inputPower_toReal e.μ n (xs, ys)
        have hws : e.winsSet S (xs, ys) ↔
            ∀ j, j ∈ S → e.g.accepts (xs j) (ys j) (decA j) (decB j) := by
          constructor
          · intro h j hj
            obtain ⟨h1, h2⟩ := hdec (xs, ys) htr j hj
            have := h j hj
            unfold Extraction.wins at this
            rw [h1, h2] at this; exact this
          · intro h j hj
            obtain ⟨h1, h2⟩ := hdec (xs, ys) htr j hj
            unfold Extraction.wins
            rw [h1, h2]; exact h j hj
        have hprod : ∏ j, f j (xs j) (ys j) =
            (∏ j, (e.μ (xs j, ys j)).toReal) *
              (if ∀ j, j ∈ S → e.g.accepts (xs j) (ys j) (decA j) (decB j) then 1 else 0) := by
          simp only [f]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_boole]
          simp
        rw [hprod, hP]
        by_cases hW : e.winsSet S (xs, ys)
        · rw [if_pos hW, if_pos (hws.1 hW), mul_one, div_eq_inv_mul]
        · rw [if_neg hW, if_neg (fun h => hW (hws.2 h))]; simp
      rw [hQ]
      -- split the product into three parts
      have hsplit : ∀ j, f j (xs j) (ys j) =
          (if h : i < j then f j (xs j) (sy0 ⟨j, h⟩) else 1) *
          (if h : j < i then f j (px0 ⟨j, h⟩) (ys j) else 1) *
          (if j = i then f j (xs j) (ys j) else 1) := by
        intro j
        rcases lt_trichotomy j i with hji | hji | hji
        · have hx : xs j = px0 ⟨j, hji⟩ := by rw [← hpre']
          rw [dif_neg (by omega), dif_pos hji, if_neg (by omega), hx]; ring
        · subst hji; simp
        · have hy : ys j = sy0 ⟨j, hji⟩ := by rw [← hsuf']
          rw [dif_pos hji, dif_neg (by omega), if_neg (by omega), hy]; ring
      rw [Finset.prod_congr rfl (fun j _ => hsplit j), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true, w]
      ring
    · rw [if_neg hV]
      simp only [Prod.mk.injEq, not_and] at hV
      simp only [Φ, Ψ]
      by_cases hpre : (fun j : {j : Fin n // j < i} => xs j) = px0
      · by_cases hsuf : (fun j : {j : Fin n // i < j} => ys j) = sy0
        · have htr : ¬ e.trace (xs, ys) = τ := hV hpre hsuf
          by_cases hCA : CA xs
          · by_cases hCB : CB ys
            · exfalso; apply htr
              obtain ⟨ys0, h1⟩ := hCA
              obtain ⟨xs0, h2⟩ := hCB
              rw [← h1]
              exact l42_rect e xs xs0 ys0 ys (h1.trans h2.symm)
            · rw [if_neg (show ¬ ((fun j : {j : Fin n // i < j} => ys j) = sy0 ∧ CB ys) from
                fun h => hCB h.2)]; ring
          · rw [if_neg (fun h => hCA h.2)]; ring
        · rw [if_neg (show ¬ ((fun j : {j : Fin n // i < j} => ys j) = sy0 ∧ CB ys) from
            fun h => hsuf h.1)]; ring
      · rw [if_neg (fun h => hpre h.1)]; ring
  have hα : ∀ z : Extraction.Inputs X Y n,
      (Extraction.pre z i, Extraction.suf z i, e.trace z) = (px0, sy0, τ) →
        e.outputA z i = α z.1 := by
    intro z hz
    simp only [Prod.mk.injEq] at hz
    have hex : ∃ ys, e.trace (z.1, ys) = τ := ⟨z.2, hz.2.2⟩
    simp only [α, dif_pos hex]
    rw [l42_outA_local e z.1 z.2 hex.choose (hz.2.2.trans hex.choose_spec.symm)]
  have hβ : ∀ z : Extraction.Inputs X Y n,
      (Extraction.pre z i, Extraction.suf z i, e.trace z) = (px0, sy0, τ) →
        e.outputB z i = β z.2 := by
    intro z hz
    simp only [Prod.mk.injEq] at hz
    have hex : ∃ xs, e.trace (xs, z.2) = τ := ⟨z.1, hz.2.2⟩
    simp only [β, dif_pos hex]
    rw [l42_outB_local e z.1 hex.choose z.2 (hz.2.2.trans hex.choose_spec.symm)]
  exact l42_abstract e.Q (fun xs => xs i) (fun ys => ys i) (fun z => e.outputA z i)
    (fun z => e.outputB z i) (fun z => (Extraction.pre z i, Extraction.suf z i, e.trace z))
    (px0, sy0, τ) w Φ Ψ α β hw hΦ hΨ hq hα hβ x y

