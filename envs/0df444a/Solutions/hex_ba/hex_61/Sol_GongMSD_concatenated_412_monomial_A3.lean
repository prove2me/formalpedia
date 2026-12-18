-- Prove2me | solution 1 for GongMSD.concatenated_412_monomial_A3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:56:28.811088+00:00
-- url     : https://prove2.me/submissions/fc427d2e-8006-40d0-8828-e922eacc15cc

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace C412

abbrev F4 := BinField 2

lemma card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num)

lemma two_eq_zero_F4 : (2 : F4) = 0 := by
  have := CharTwo.add_self_eq_zero (1 : F4); rw [← this]; norm_num

lemma cube_F4 (x : F4) (hx : x ≠ 0) : x ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx; rwa [card_F4] at h

lemma psum0 : ∑ _a : F4, (1 : F4) = 0 := by
  rw [Finset.sum_const, Finset.card_univ, card_F4]
  rw [nsmul_eq_mul, mul_one]
  have : ((4 : ℕ) : F4) = 2 * 2 := by norm_num
  rw [this, two_eq_zero_F4, zero_mul]

lemma psum1 : ∑ a : F4, a = 0 := by
  have := FiniteField.sum_pow_lt_card_sub_one (K := F4) 1 (by rw [card_F4]; norm_num)
  simpa using this

lemma psum2 : ∑ a : F4, a ^ 2 = 0 :=
  FiniteField.sum_pow_lt_card_sub_one (K := F4) 2 (by rw [card_F4]; norm_num)

lemma psum3 : ∑ a : F4, a ^ 3 = 1 := by
  have h : ∀ a : F4, a ^ 3 = if a = 0 then 0 else 1 := by
    intro a; split_ifs with ha
    · rw [ha]; ring
    · exact cube_F4 a ha
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (Finset.univ.filter fun a : F4 => ¬ a = 0).card = 3 := by
    rw [Finset.filter_ne' Finset.univ (0 : F4), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_F4]
  rw [hc]
  have : ((3 : ℕ) : F4) = 1 + 2 := by norm_num
  rw [this, two_eq_zero_F4, add_zero]

lemma ind_eq (a b : F4) : (if a = b then (1 : F4) else 0) = 1 + a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
  have e : 1 + a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 = 1 + (a + b) ^ 3 := by
    have : (a + b) ^ 3 = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 + 2 * (a ^ 2 * b + a * b ^ 2) := by ring
    rw [this, two_eq_zero_F4]; ring
  rw [e]
  split_ifs with h
  · rw [h, CharTwo.add_self_eq_zero]; ring
  · have hab : a + b ≠ 0 := by
      intro h'; apply h; have := CharTwo.add_eq_zero.mp h'; exact this
    rw [cube_F4 _ hab, CharTwo.add_self_eq_zero]

variable {m : ℕ}

lemma sum_snoc {R : Type*} [AddCommMonoid R] (f : (Fin (m + 1) → F4) → R) :
    ∑ x, f x = ∑ x' : Fin m → F4, ∑ a : F4, f (Fin.snoc x' a) := by
  rw [← (Fin.snocEquiv (fun _ => F4)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma card_snoc (P : (Fin (m + 1) → F4) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ x' : Fin m → F4, (Finset.univ.filter fun a : F4 => P (Fin.snoc x' a)).card := by
  rw [Finset.card_filter, sum_snoc]
  apply Finset.sum_congr rfl; intro x' _; rw [Finset.card_filter]

lemma evMonVec_snoc (e : Fin m → ℕ) (j : ℕ) (x : Fin (m + 1) → F4) :
    evMonVec (Fin.snoc e j : Fin (m + 1) → ℕ) x = evMonVec e (Fin.init x) * x (Fin.last m) ^ j := by
  unfold evMonVec
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- span of monomials with exponent vectors in `E` -/
def monSpan (m : ℕ) (E : (Fin m → ℕ) → Prop) : Submodule F4 ((Fin m → F4) → F4) :=
  Submodule.span F4 {f | ∃ e, E e ∧ f = evMonVec e}

lemma lift_mem (E : (Fin m → ℕ) → Prop) (E' : (Fin (m + 1) → ℕ) → Prop) (j : ℕ)
    (hE : ∀ e, E e → E' (Fin.snoc e j)) (h : (Fin m → F4) → F4) (hh : h ∈ monSpan m E) :
    (fun x : Fin (m + 1) → F4 => h (Fin.init x) * x (Fin.last m) ^ j) ∈ monSpan (m + 1) E' := by
  unfold monSpan at hh
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, rfl⟩ := hf
    apply Submodule.subset_span
    exact ⟨Fin.snoc e j, hE e he, by funext x; rw [evMonVec_snoc]⟩
  | zero => simp only [Pi.zero_apply, zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have : (fun x : Fin (m + 1) → F4 => (f + g) (Fin.init x) * x (Fin.last m) ^ j) =
        (fun x => f (Fin.init x) * x (Fin.last m) ^ j) + (fun x => g (Fin.init x) * x (Fin.last m) ^ j) := by
      funext x; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    have : (fun x : Fin (m + 1) → F4 => (c • f) (Fin.init x) * x (Fin.last m) ^ j) =
        c • (fun x => f (Fin.init x) * x (Fin.last m) ^ j) := by
      funext x; simp [mul_assoc]
    rw [this]; exact Submodule.smul_mem _ c hf

/-- Interpolation: every function is a polynomial with exponents `≤ 3`. -/
lemma interp : ∀ (m : ℕ) (g : (Fin m → F4) → F4), g ∈ monSpan m (fun e => ∀ i, e i ≤ 3) := by
  intro m
  induction m with
  | zero =>
    intro g
    have : g = g Fin.elim0 • evMonVec (Fin.elim0 : Fin 0 → ℕ) := by
      funext x
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      simp [evMonVec, hx]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, rfl⟩)
  | succ m ih =>
    intro g
    set gb : F4 → (Fin m → F4) → F4 := fun b x' => g (Fin.snoc x' b)
    have hrepr : g = fun x => ∑ b : F4, gb b (Fin.init x) *
        (1 + x (Fin.last m) ^ 3 + x (Fin.last m) ^ 2 * b + x (Fin.last m) * b ^ 2 + b ^ 3) := by
      funext x
      simp_rw [← ind_eq]
      rw [Finset.sum_eq_single (x (Fin.last m))]
      · simp [gb, Fin.snoc_init_self]
      · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
      · simp
    rw [hrepr]
    have hsum : ∀ b : F4, (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) *
        (1 + x (Fin.last m) ^ 3 + x (Fin.last m) ^ 2 * b + x (Fin.last m) * b ^ 2 + b ^ 3)) ∈
        monSpan (m + 1) (fun e => ∀ i, e i ≤ 3) := by
      intro b
      have hlift : ∀ j ≤ 3, (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) * x (Fin.last m) ^ j) ∈
          monSpan (m + 1) (fun e => ∀ i, e i ≤ 3) := by
        intro j hj
        apply lift_mem _ _ j _ _ (ih (gb b))
        intro e he i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last, hj]
        · simp [Fin.snoc_castSucc, he i]
      have e1 : (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) *
          (1 + x (Fin.last m) ^ 3 + x (Fin.last m) ^ 2 * b + x (Fin.last m) * b ^ 2 + b ^ 3)) =
          (1 + b ^ 3) • (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) * x (Fin.last m) ^ 0) +
          (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) * x (Fin.last m) ^ 3) +
          b • (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) * x (Fin.last m) ^ 2) +
          (b ^ 2) • (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) * x (Fin.last m) ^ 1) := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hlift 0 (by norm_num))) (hlift 3 le_rfl))
        (Submodule.smul_mem _ _ (hlift 2 (by norm_num)))) (Submodule.smul_mem _ _ (hlift 1 (by norm_num)))
    have : (fun x : Fin (m + 1) → F4 => ∑ b : F4, gb b (Fin.init x) *
        (1 + x (Fin.last m) ^ 3 + x (Fin.last m) ^ 2 * b + x (Fin.last m) * b ^ 2 + b ^ 3)) =
        ∑ b : F4, (fun x : Fin (m + 1) → F4 => gb b (Fin.init x) *
        (1 + x (Fin.last m) ^ 3 + x (Fin.last m) ^ 2 * b + x (Fin.last m) * b ^ 2 + b ^ 3)) := by
      funext x; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ (fun b _ => hsum b)

/-! ### Column decompositions -/

/-- `{h(x') x_last + k(x') : h ∈ W}` -/
def T1 (W : Submodule F4 ((Fin m → F4) → F4)) : Submodule F4 ((Fin (m + 1) → F4) → F4) where
  carrier := {f | ∃ h ∈ W, ∃ k : (Fin m → F4) → F4,
    f = fun x => h (Fin.init x) * x (Fin.last m) + k (Fin.init x)}
  zero_mem' := ⟨0, W.zero_mem, 0, by funext x; simp⟩
  add_mem' := by
    rintro f g ⟨h, hh, k, rfl⟩ ⟨h', hh', k', rfl⟩
    exact ⟨h + h', W.add_mem hh hh', k + k', by funext x; simp; ring⟩
  smul_mem' := by
    rintro c f ⟨h, hh, k, rfl⟩
    exact ⟨c • h, W.smul_mem c hh, c • k, by funext x; simp; ring⟩

lemma mem_T1 (W : Submodule F4 ((Fin m → F4) → F4)) (h : (Fin m → F4) → F4) (hh : h ∈ W)
    (k : (Fin m → F4) → F4) :
    (fun x : Fin (m + 1) → F4 => h (Fin.init x) * x (Fin.last m) + k (Fin.init x)) ∈ T1 W :=
  ⟨h, hh, k, rfl⟩

lemma T1_mono {W W' : Submodule F4 ((Fin m → F4) → F4)} (hW : W ≤ W') : T1 W ≤ T1 W' := by
  rintro f ⟨h, hh, k, rfl⟩; exact ⟨h, hW hh, k, rfl⟩

/-- `{p(x') + q(x') x_last + r(x') x_last² : r ∈ W}` -/
def T2 (W : Submodule F4 ((Fin m → F4) → F4)) : Submodule F4 ((Fin (m + 1) → F4) → F4) where
  carrier := {f | ∃ r ∈ W, ∃ p q : (Fin m → F4) → F4,
    f = fun x => p (Fin.init x) + q (Fin.init x) * x (Fin.last m) + r (Fin.init x) * x (Fin.last m) ^ 2}
  zero_mem' := ⟨0, W.zero_mem, 0, 0, by funext x; simp⟩
  add_mem' := by
    rintro f g ⟨r, hr, p, q, rfl⟩ ⟨r', hr', p', q', rfl⟩
    exact ⟨r + r', W.add_mem hr hr', p + p', q + q', by funext x; simp; ring⟩
  smul_mem' := by
    rintro c f ⟨r, hr, p, q, rfl⟩
    exact ⟨c • r, W.smul_mem c hr, c • p, c • q, by funext x; simp; ring⟩

/-- the lexicographically-bounded monomial spaces -/
def monsP (m : ℕ) (top : Fin m → ℕ) : Submodule F4 ((Fin m → F4) → F4) :=
  monSpan m (fun e => (∀ i, e i ≤ 3) ∧ LexLt e top)

lemma lex_snoc_last (e : Fin m → ℕ) (j t : ℕ) (top : Fin m → ℕ) (hj : j < t) :
    LexLt (Fin.snoc e j : Fin (m + 1) → ℕ) (Fin.snoc top t) := by
  refine ⟨Fin.last m, by simp [hj], fun k hk => ?_⟩
  exact absurd hk (not_lt.mpr (Fin.le_last k))

lemma lex_snoc_eq (e top : Fin m → ℕ) (t : ℕ) (h : LexLt e top) :
    LexLt (Fin.snoc e t : Fin (m + 1) → ℕ) (Fin.snoc top t) := by
  obtain ⟨i, hi, hj⟩ := h
  refine ⟨Fin.castSucc i, by simpa using hi, fun k hk => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
    exact hj k' (by simpa using hk)
  · simp

lemma const_snoc (c : ℕ) : (fun _ : Fin (m + 1) => c) = Fin.snoc (fun _ : Fin m => c) c := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- analysis of `LexLt f (c, …, c)` -/
lemma lex_const_cases (f : Fin (m + 1) → ℕ) (c : ℕ) (h : LexLt f (fun _ => c)) :
    f (Fin.last m) < c ∨ (f (Fin.last m) = c ∧ LexLt (Fin.init f) (fun _ => c)) := by
  obtain ⟨i, hi, hj⟩ := h
  by_cases hil : i = Fin.last m
  · left; rw [← hil]; exact hi
  · right
    have hi' : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hil
    refine ⟨hj _ hi', ?_⟩
    obtain ⟨i', rfl⟩ : ∃ i' : Fin m, i = Fin.castSucc i' := ⟨i.castPred hil, by simp⟩
    refine ⟨i', by simpa [Fin.init] using hi, fun k hk => ?_⟩
    simpa [Fin.init] using hj (Fin.castSucc k) (by simpa using hk)

lemma funInit_mem (E' : (Fin (m + 1) → ℕ) → Prop) (j : ℕ)
    (hE : ∀ e : Fin m → ℕ, (∀ i, e i ≤ 3) → E' (Fin.snoc e j)) (k : (Fin m → F4) → F4) :
    (fun x : Fin (m + 1) → F4 => k (Fin.init x) * x (Fin.last m) ^ j) ∈ monSpan (m + 1) E' :=
  lift_mem _ E' j hE k (interp m k)

lemma snoc_le3 (e : Fin m → ℕ) (he : ∀ i, e i ≤ 3) (j : ℕ) (hj : j ≤ 3) :
    ∀ i, (Fin.snoc e j : Fin (m + 1) → ℕ) i ≤ 3 := by
  intro i; refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [hj]
  · simp [he i]

lemma mons1_succ : monsP (m + 1) (fun _ => 1) = T1 (monsP m (fun _ => 1)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨e, ⟨he3, hel⟩, rfl⟩
    have hsplit : e = Fin.snoc (Fin.init e) (e (Fin.last m)) := (Fin.snoc_init_self e).symm
    have hinit3 : ∀ i, Fin.init e i ≤ 3 := fun i => he3 _
    rcases lex_const_cases e 1 hel with h0 | ⟨h1, hl⟩
    · have h0' : e (Fin.last m) = 0 := by omega
      refine ⟨0, Submodule.zero_mem _, evMonVec (Fin.init e), ?_⟩
      funext x; rw [hsplit, evMonVec_snoc, h0']; simp
    · refine ⟨evMonVec (Fin.init e), Submodule.subset_span ⟨Fin.init e, ⟨hinit3, hl⟩, rfl⟩, 0, ?_⟩
      funext x; rw [hsplit, evMonVec_snoc, h1]; simp
  · rintro f ⟨h, hh, k, rfl⟩
    have e1 : (fun x : Fin (m + 1) → F4 => h (Fin.init x) * x (Fin.last m) + k (Fin.init x)) =
        (fun x => h (Fin.init x) * x (Fin.last m) ^ 1) + (fun x => k (Fin.init x) * x (Fin.last m) ^ 0) := by
      funext x; simp
    rw [e1]
    apply Submodule.add_mem
    · apply lift_mem _ _ 1 _ h hh
      rintro e ⟨he3, hel⟩
      refine ⟨snoc_le3 e he3 1 (by norm_num), ?_⟩
      rw [const_snoc]; exact lex_snoc_eq _ _ _ hel
    · apply funInit_mem
      intro e he3
      refine ⟨snoc_le3 e he3 0 (by norm_num), ?_⟩
      rw [const_snoc]; exact lex_snoc_last _ _ _ _ (by norm_num)

lemma mons2_succ : monsP (m + 1) (fun _ => 2) = T2 (monsP m (fun _ => 2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨e, ⟨he3, hel⟩, rfl⟩
    have hsplit : e = Fin.snoc (Fin.init e) (e (Fin.last m)) := (Fin.snoc_init_self e).symm
    have hinit3 : ∀ i, Fin.init e i ≤ 3 := fun i => he3 _
    rcases lex_const_cases e 2 hel with h0 | ⟨h2, hl⟩
    · rcases (show e (Fin.last m) = 0 ∨ e (Fin.last m) = 1 by omega) with h0' | h1'
      · refine ⟨0, Submodule.zero_mem _, evMonVec (Fin.init e), 0, ?_⟩
        funext x; rw [hsplit, evMonVec_snoc, h0']; simp
      · refine ⟨0, Submodule.zero_mem _, 0, evMonVec (Fin.init e), ?_⟩
        funext x; rw [hsplit, evMonVec_snoc, h1']; simp
    · refine ⟨evMonVec (Fin.init e), Submodule.subset_span ⟨Fin.init e, ⟨hinit3, hl⟩, rfl⟩, 0, 0, ?_⟩
      funext x; rw [hsplit, evMonVec_snoc, h2]; simp
  · rintro f ⟨r, hr, p, q, rfl⟩
    have e1 : (fun x : Fin (m + 1) → F4 =>
        p (Fin.init x) + q (Fin.init x) * x (Fin.last m) + r (Fin.init x) * x (Fin.last m) ^ 2) =
        (fun x => p (Fin.init x) * x (Fin.last m) ^ 0) + (fun x => q (Fin.init x) * x (Fin.last m) ^ 1) +
          (fun x => r (Fin.init x) * x (Fin.last m) ^ 2) := by
      funext x; simp
    rw [e1]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply funInit_mem
        intro e he3
        refine ⟨snoc_le3 e he3 0 (by norm_num), ?_⟩
        rw [const_snoc]; exact lex_snoc_last _ _ _ _ (by norm_num)
      · apply funInit_mem
        intro e he3
        refine ⟨snoc_le3 e he3 1 (by norm_num), ?_⟩
        rw [const_snoc]; exact lex_snoc_last _ _ _ _ (by norm_num)
    · apply lift_mem _ _ 2 _ r hr
      rintro e ⟨he3, hel⟩
      refine ⟨snoc_le3 e he3 2 (by norm_num), ?_⟩
      rw [const_snoc]; exact lex_snoc_eq _ _ _ hel

lemma monsP_zero (top : Fin 0 → ℕ) : monsP 0 top = ⊥ := by
  unfold monsP monSpan
  rw [Submodule.span_eq_bot]
  rintro f ⟨e, ⟨_, ⟨i, _, _⟩⟩, _⟩
  exact i.elim0

lemma stab_succ : concatStab (F := F4) (m + 1) = T1 (concatStab m) := by
  classical
  apply le_antisymm
  · show Submodule.span F4 _ ≤ _
    apply Submodule.span_le.mpr
    rintro f (⟨g, hg, rfl⟩ | ⟨P, rfl⟩)
    · exact ⟨g, hg, 0, by funext x; simp⟩
    · refine ⟨0, Submodule.zero_mem _, fun x' => if x' = P then 1 else 0, ?_⟩
      funext x; simp
  · rintro f ⟨h, hh, k, rfl⟩
    show _ ∈ Submodule.span F4 _
    apply Submodule.add_mem
    · exact Submodule.subset_span (Or.inl ⟨h, hh, rfl⟩)
    · have : (fun x : Fin (m + 1) → F4 => k (Fin.init x)) =
          ∑ P : Fin m → F4, k P • (fun x : Fin (m + 1) → F4 => if Fin.init x = P then (1 : F4) else 0) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp
      rw [this]
      exact Submodule.sum_mem _ (fun P _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨P, rfl⟩)))

lemma concatStab_eq : ∀ m : ℕ, concatStab (F := F4) m = monsP m (fun _ => 1) := by
  intro m
  induction m with
  | zero => rw [monsP_zero]; rfl
  | succ m ih => rw [stab_succ, mons1_succ, ih]

/-- `L_m = S_m ⊔ ⟨Π_m⟩` -/
def Lsp (m : ℕ) : Submodule F4 ((Fin m → F4) → F4) :=
  concatStab m ⊔ Submodule.span F4 {concatLogical m}

lemma logical_succ (x : Fin (m + 1) → F4) :
    concatLogical (m + 1) x = concatLogical m (Fin.init x) * x (Fin.last m) := rfl

lemma L_succ : Lsp (m + 1) = T1 (Lsp m) := by
  apply le_antisymm
  · apply sup_le
    · rw [stab_succ]; exact T1_mono le_sup_left
    · rw [Submodule.span_le]
      rintro f rfl
      refine ⟨concatLogical m, ?_, 0, ?_⟩
      · show concatLogical m ∈ concatStab m ⊔ Submodule.span F4 {concatLogical m}
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · funext x; rw [logical_succ]; simp
  · rintro f ⟨h, hh, k, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hh
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
    have e1 : (fun x : Fin (m + 1) → F4 =>
        ((s + c • concatLogical m : (Fin m → F4) → F4)) (Fin.init x) * x (Fin.last m) +
        k (Fin.init x)) =
        (fun x => s (Fin.init x) * x (Fin.last m) + k (Fin.init x)) + c • concatLogical (m + 1) := by
      funext x; simp [logical_succ]; ring
    rw [e1]
    show _ ∈ concatStab (m + 1) ⊔ Submodule.span F4 {concatLogical (m + 1)}
    apply Submodule.add_mem
    · apply Submodule.mem_sup_left
      rw [stab_succ]; exact mem_T1 _ s hs k
    · exact Submodule.mem_sup_right
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))

/-! ### Orthogonality -/

def uu (v : (Fin (m + 1) → F4) → F4) (x' : Fin m → F4) : F4 := ∑ a : F4, a * v (Fin.snoc x' a)
def cs (v : (Fin (m + 1) → F4) → F4) (x' : Fin m → F4) : F4 := ∑ a : F4, v (Fin.snoc x' a)

lemma dot_T1 (v : (Fin (m + 1) → F4) → F4) (h k : (Fin m → F4) → F4) :
    v ⬝ᵥ (fun x : Fin (m + 1) → F4 => h (Fin.init x) * x (Fin.last m) + k (Fin.init x)) =
      uu v ⬝ᵥ h + cs v ⬝ᵥ k := by
  unfold dotProduct uu cs
  rw [sum_snoc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x' _
  simp only [Fin.init_snoc, Fin.snoc_last]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _; ring

lemma orth_T1 (v : (Fin (m + 1) → F4) → F4) (W : Submodule F4 ((Fin m → F4) → F4)) :
    IsOrthTo v (T1 W) ↔ (∀ x', cs v x' = 0) ∧ IsOrthTo (uu v) W := by
  classical
  constructor
  · intro h
    constructor
    · intro x'0
      have hk := h _ (mem_T1 W 0 W.zero_mem (fun x' => if x' = x'0 then (1 : F4) else 0))
      have := (dot_T1 v 0 (fun x' => if x' = x'0 then (1 : F4) else 0)).symm.trans hk
      simpa [dotProduct, Finset.sum_ite_eq'] using this
    · intro w hw
      have hk := h _ (mem_T1 W w hw 0)
      have := (dot_T1 v w 0).symm.trans hk
      simpa [dotProduct] using this
  · rintro ⟨hc, hu⟩ f ⟨h, hh, k, rfl⟩
    rw [dot_T1, hu h hh]
    have : cs v = 0 := funext hc
    rw [this, zero_dotProduct, add_zero]

lemma orthL : ∀ m : ℕ, orthSpace (Lsp m) = monsP m (fun _ => 2) := by
  intro m
  induction m with
  | zero =>
    rw [monsP_zero]
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      have h1 : concatLogical 0 ∈ Lsp 0 :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have := hv _ h1
      have hc : concatLogical (F := F4) 0 = fun _ => 1 := rfl
      rw [hc] at this
      simp only [dotProduct, mul_one] at this
      funext x
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      rw [Fintype.sum_unique] at this
      rw [hx, Pi.zero_apply]
      convert this
    · intro hv; subst hv; intro w _; simp
  | succ m ih =>
    ext v
    show IsOrthTo v (Lsp (m + 1)) ↔ v ∈ monsP (m + 1) (fun _ => 2)
    rw [L_succ, orth_T1, mons2_succ]
    have hih : IsOrthTo (uu v) (Lsp m) ↔ uu v ∈ monsP m (fun _ => 2) := by
      rw [← ih]; rfl
    rw [hih]
    constructor
    · rintro ⟨hc, hu⟩
      refine ⟨uu v, hu, fun x' => ∑ b : F4, v (Fin.snoc x' b) * (1 + b ^ 3),
        fun x' => ∑ b : F4, v (Fin.snoc x' b) * b ^ 2, ?_⟩
      funext x
      set a := x (Fin.last m)
      have hx : v x = ∑ b : F4, v (Fin.snoc (Fin.init x) b) * (if a = b then 1 else 0) := by
        rw [Finset.sum_eq_single a]
        · simp [a, Fin.snoc_init_self]
        · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
        · simp
      rw [hx]
      simp_rw [ind_eq]
      have hcx := hc (Fin.init x)
      unfold cs at hcx
      unfold uu
      have e : ∀ b : F4, v (Fin.snoc (Fin.init x) b) * (1 + a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) =
          v (Fin.snoc (Fin.init x) b) * (1 + b ^ 3) + v (Fin.snoc (Fin.init x) b) * b ^ 2 * a +
            b * v (Fin.snoc (Fin.init x) b) * a ^ 2 + a ^ 3 * v (Fin.snoc (Fin.init x) b) := by
        intro b; ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, hcx, mul_zero, add_zero]
    · rintro ⟨r, hr, p, q, rfl⟩
      have hcs : ∀ x', cs (fun x : Fin (m + 1) → F4 => p (Fin.init x) + q (Fin.init x) * x (Fin.last m) +
          r (Fin.init x) * x (Fin.last m) ^ 2) x' = 0 := by
        intro x'
        unfold cs
        simp only [Fin.init_snoc, Fin.snoc_last]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [psum1, psum2]
        have : ∑ _a : F4, p x' = p x' * ∑ _a : F4, (1 : F4) := by rw [Finset.mul_sum]; simp
        rw [this, psum0]; ring
      have hu : uu (fun x : Fin (m + 1) → F4 => p (Fin.init x) + q (Fin.init x) * x (Fin.last m) +
          r (Fin.init x) * x (Fin.last m) ^ 2) = r := by
        funext x'
        unfold uu
        simp only [Fin.init_snoc, Fin.snoc_last]
        have e : ∀ a : F4, a * (p x' + q x' * a + r x' * a ^ 2) =
            p x' * a + q x' * a ^ 2 + r x' * a ^ 3 := by intro a; ring
        simp_rw [e]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, psum1, psum2, psum3]; ring
      exact ⟨hcs, by rw [hu]; exact hr⟩

/-- `ev(x_1² ⋯ x_m²)` -/
def v2 (m : ℕ) : (Fin m → F4) → F4 := evMonVec (fun _ : Fin m => 2)

lemma v2_succ (x : Fin (m + 1) → F4) : v2 (m + 1) x = v2 m (Fin.init x) * x (Fin.last m) ^ 2 := by
  unfold v2; rw [const_snoc, evMonVec_snoc]

lemma cs_v2 : ∀ x', cs (v2 (m + 1)) x' = 0 := by
  intro x'; unfold cs; simp only [v2_succ, Fin.init_snoc, Fin.snoc_last]
  rw [← Finset.mul_sum, psum2, mul_zero]

lemma uu_v2 : uu (v2 (m + 1)) = v2 m := by
  funext x'; unfold uu; simp only [v2_succ, Fin.init_snoc, Fin.snoc_last]
  have e : ∀ a : F4, a * (v2 m x' * a ^ 2) = v2 m x' * a ^ 3 := by intro a; ring
  simp_rw [e]; rw [← Finset.mul_sum, psum3, mul_one]

lemma v2_orthS : ∀ m : ℕ, IsOrthTo (v2 m) (concatStab m) := by
  intro m
  induction m with
  | zero => intro w hw; have : w = 0 := (Submodule.mem_bot F4).mp hw
            rw [this, dotProduct_zero]
  | succ m ih => rw [stab_succ, orth_T1, uu_v2]; exact ⟨cs_v2, ih⟩

lemma v2_notOrthL : ∀ m : ℕ, ¬ IsOrthTo (v2 m) (Lsp m) := by
  intro m
  induction m with
  | zero =>
    intro h
    have h1 : concatLogical 0 ∈ Lsp 0 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have := h _ h1
    have hc : concatLogical (F := F4) 0 = fun _ => 1 := rfl
    rw [hc] at this
    simp [dotProduct, v2, evMonVec] at this
  | succ m ih => rw [L_succ, orth_T1, uu_v2]; exact fun h => ih h.2

/-! ### Distances -/

lemma hn_eq (f : (Fin m → F4) → F4) : hammingNorm f = (Finset.univ.filter fun x => f x ≠ 0).card := rfl

lemma col3 (c d : F4) (hc : c ≠ 0) : (Finset.univ.filter fun a : F4 => c * a + d ≠ 0).card = 3 := by
  have e : (Finset.univ.filter fun a : F4 => c * a + d ≠ 0) =
      Finset.univ.filter fun a : F4 => a ≠ -(d * c⁻¹) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h h'; apply h; rw [h']; field_simp; ring
    · intro h h'; apply h; field_simp; linear_combination h'
  rw [e, Finset.filter_ne' Finset.univ, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_F4]

lemma sum_ite_card {κ : Type*} [Fintype κ] (P : κ → Prop) [DecidablePred P] (c : ℕ) :
    ∑ x, (if P x then c else 0) = c * (Finset.univ.filter P).card := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

lemma hamming_T1 (h k : (Fin m → F4) → F4) :
    3 * hammingNorm h ≤ hammingNorm (fun x : Fin (m + 1) → F4 => h (Fin.init x) * x (Fin.last m) + k (Fin.init x)) := by
  rw [hn_eq, hn_eq, card_snoc]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rw [← sum_ite_card]
  apply Finset.sum_le_sum
  intro x' _
  split_ifs with hx
  · rw [col3 _ _ hx]
  · exact Nat.zero_le _

lemma hamming_logical : ∀ m : ℕ, hammingNorm (concatLogical (F := F4) m) = 3 ^ m := by
  intro m
  induction m with
  | zero =>
    rw [hn_eq]
    have hc : concatLogical (F := F4) 0 = fun _ => 1 := rfl
    rw [hc]; simp
  | succ m ih =>
    rw [hn_eq, card_snoc]
    simp only [logical_succ, Fin.init_snoc, Fin.snoc_last]
    have : ∀ x' : Fin m → F4, (Finset.univ.filter fun a : F4 => concatLogical m x' * a ≠ 0).card =
        if concatLogical m x' ≠ 0 then 3 else 0 := by
      intro x'
      split_ifs with hx
      · have := col3 (concatLogical m x') 0 hx; simpa using this
      · push Not at hx; simp [hx]
    simp_rw [this]
    rw [sum_ite_card, ← hn_eq, ih, pow_succ]; ring

lemma xlower : ∀ (m : ℕ) (f : (Fin m → F4) → F4), f ∈ Lsp m → f ∉ concatStab m → 3 ^ m ≤ hammingNorm f := by
  intro m
  induction m with
  | zero =>
    intro f _ hf
    have hne : f ≠ 0 := by intro h; apply hf; rw [h]; exact Submodule.zero_mem _
    have := hammingNorm_ne_zero_iff.mpr hne
    simp only [pow_zero]; omega
  | succ m ih =>
    intro f hf hns
    rw [L_succ] at hf
    obtain ⟨h, hh, k, rfl⟩ := hf
    have hhs : h ∉ concatStab m := by
      intro h'; apply hns; rw [stab_succ]; exact mem_T1 _ h h' k
    have := ih h hh hhs
    have h2 := hamming_T1 h k
    rw [pow_succ]; omega

lemma logical_notMem (m : ℕ) : concatLogical (F := F4) m ∉ concatStab m := by
  intro h
  apply v2_notOrthL m
  intro w hw
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [dotProduct_add, v2_orthS m s hs, dotProduct_smul, v2_orthS m _ h, smul_zero, add_zero]

lemma xDist (m : ℕ) : xDistanceOf (Lsp m) (concatStab (F := F4) m) = 3 ^ m := by
  apply le_antisymm
  · have h1 : concatLogical (F := F4) m ∈ Lsp m :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    unfold xDistanceOf
    refine iInf_le_of_le (concatLogical m) (iInf_le_of_le h1 (iInf_le_of_le (logical_notMem m) ?_))
    rw [hamming_logical]; push_cast; exact le_rfl
  · unfold xDistanceOf
    refine le_iInf fun v => le_iInf fun hv => le_iInf fun hns => ?_
    have := xlower m v hv hns
    exact_mod_cast this

lemma col2 (v : F4 → F4) (hs : ∑ a, v a = 0) (hu : ∑ a, a * v a ≠ 0) :
    2 ≤ (Finset.univ.filter fun a : F4 => v a ≠ 0).card := by
  by_contra hlt
  push Not at hlt
  have hle : (Finset.univ.filter fun a : F4 => v a ≠ 0).card ≤ 1 := by omega
  rw [Finset.card_le_one] at hle
  by_cases hex : ∃ a0, v a0 ≠ 0
  · obtain ⟨a0, ha0⟩ := hex
    have hz : ∀ a, a ≠ a0 → v a = 0 := by
      intro a ha
      by_contra hva
      exact ha (hle a (by simp [hva]) a0 (by simp [ha0]))
    rw [Finset.sum_eq_single a0 (fun a _ ha => hz a ha) (by simp)] at hs
    exact ha0 hs
  · push Not at hex
    apply hu
    simp [hex]

lemma hamming_col (v : (Fin (m + 1) → F4) → F4) (hc : ∀ x', cs v x' = 0) :
    2 * hammingNorm (uu v) ≤ hammingNorm v := by
  rw [hn_eq, hn_eq, card_snoc, ← sum_ite_card]
  apply Finset.sum_le_sum
  intro x' _
  split_ifs with hx
  · exact col2 (fun a => v (Fin.snoc x' a)) (hc x') hx
  · exact Nat.zero_le _

lemma zlower : ∀ (m : ℕ) (v : (Fin m → F4) → F4), IsOrthTo v (concatStab m) → ¬ IsOrthTo v (Lsp m) →
    2 ^ m ≤ hammingNorm v := by
  intro m
  induction m with
  | zero =>
    intro v _ hv
    have hne : v ≠ 0 := by
      intro h; apply hv; rw [h]; intro w _; simp
    have := hammingNorm_ne_zero_iff.mpr hne
    simp only [pow_zero]; omega
  | succ m ih =>
    intro v h1 h2
    rw [stab_succ, orth_T1] at h1
    rw [L_succ, orth_T1] at h2
    have h3 : ¬ IsOrthTo (uu v) (Lsp m) := fun h => h2 ⟨h1.1, h⟩
    have := ih (uu v) h1.2 h3
    have h4 := hamming_col v h1.1
    rw [pow_succ]; omega

/-- the weight-`2^m` witness -/
def wz : (m : ℕ) → (Fin m → F4) → F4
  | 0 => fun _ => 1
  | m + 1 => fun x => wz m (Fin.init x) * (if x (Fin.last m) = 0 ∨ x (Fin.last m) = 1 then 1 else 0)

lemma cc_sum : ∑ a : F4, (if a = 0 ∨ a = 1 then (1 : F4) else 0) = 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter fun a : F4 => a = 0 ∨ a = 1) = {0, 1} := by
    ext a; simp
  rw [this, Finset.card_pair (zero_ne_one)]
  push_cast; exact two_eq_zero_F4

lemma cc_sum1 : ∑ a : F4, a * (if a = 0 ∨ a = 1 then (1 : F4) else 0) = 1 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : (Finset.univ.filter fun a : F4 => a = 0 ∨ a = 1) = {0, 1} := by
    ext a; simp
  rw [this, Finset.sum_pair (zero_ne_one)]; ring

lemma cs_wz : ∀ x', cs (wz (m + 1)) x' = 0 := by
  intro x'; unfold cs; simp only [wz, Fin.init_snoc, Fin.snoc_last]
  rw [← Finset.mul_sum, cc_sum, mul_zero]

lemma uu_wz : uu (wz (m + 1)) = wz m := by
  funext x'; unfold uu; simp only [wz, Fin.init_snoc, Fin.snoc_last]
  have e : ∀ a : F4, a * (wz m x' * (if a = 0 ∨ a = 1 then (1 : F4) else 0)) =
      wz m x' * (a * (if a = 0 ∨ a = 1 then (1 : F4) else 0)) := by intro a; ring
  simp_rw [e]; rw [← Finset.mul_sum, cc_sum1, mul_one]

lemma wz_orthS : ∀ m : ℕ, IsOrthTo (wz m) (concatStab m) := by
  intro m
  induction m with
  | zero => intro w hw; have : w = 0 := (Submodule.mem_bot F4).mp hw
            rw [this, dotProduct_zero]
  | succ m ih => rw [stab_succ, orth_T1, uu_wz]; exact ⟨cs_wz, ih⟩

lemma wz_notOrthL : ∀ m : ℕ, ¬ IsOrthTo (wz m) (Lsp m) := by
  intro m
  induction m with
  | zero =>
    intro h
    have h1 : concatLogical 0 ∈ Lsp 0 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have := h _ h1
    have hc : concatLogical (F := F4) 0 = fun _ => 1 := rfl
    rw [hc] at this
    simp [dotProduct, wz] at this
  | succ m ih => rw [L_succ, orth_T1, uu_wz]; exact fun h => ih h.2

lemma hamming_wz : ∀ m : ℕ, hammingNorm (wz m) = 2 ^ m := by
  intro m
  induction m with
  | zero => rw [hn_eq]; simp [wz]
  | succ m ih =>
    rw [hn_eq, card_snoc]
    simp only [wz, Fin.init_snoc, Fin.snoc_last]
    have : ∀ x' : Fin m → F4,
        (Finset.univ.filter fun a : F4 => wz m x' * (if a = 0 ∨ a = 1 then (1 : F4) else 0) ≠ 0).card =
        if wz m x' ≠ 0 then 2 else 0 := by
      intro x'
      split_ifs with hx
      · have : (Finset.univ.filter fun a : F4 => wz m x' * (if a = 0 ∨ a = 1 then (1 : F4) else 0) ≠ 0) =
            {0, 1} := by
          ext a; simp [hx]; tauto
        rw [this, Finset.card_pair zero_ne_one]
      · push Not at hx; simp [hx]
    simp_rw [this]
    rw [sum_ite_card, ← hn_eq, ih, pow_succ]; ring

lemma zDist (m : ℕ) : zDistanceOf (Lsp m) (concatStab (F := F4) m) = 2 ^ m := by
  apply le_antisymm
  · unfold zDistanceOf
    refine iInf_le_of_le (wz m) (iInf_le_of_le (wz_orthS m) (iInf_le_of_le (wz_notOrthL m) ?_))
    rw [hamming_wz]; push_cast; exact le_rfl
  · unfold zDistanceOf
    refine le_iInf fun v => le_iInf fun h1 => le_iInf fun h2 => ?_
    have := zlower m v h1 h2
    exact_mod_cast this

lemma logical_eq : ∀ m : ℕ, concatLogical (F := F4) m = evMonVec (fun _ => 1) := by
  intro m
  induction m with
  | zero => funext x; simp [evMonVec]; rfl
  | succ m ih =>
    funext x
    rw [logical_succ, ih, const_snoc, evMonVec_snoc, pow_one]

lemma mons_eq (top : Fin m → ℕ) :
    Submodule.span F4 {f | ∃ e : Fin m → ℕ, (∀ i, e i ≤ 3) ∧ LexLt e top ∧ f = evMonVec e} =
      monsP m top := by
  unfold monsP monSpan
  congr 1
  ext f
  simp only [Set.mem_setOf_eq, and_assoc]

end C412

/-- **Concatenated `[[4,1,2]]_4` code as a decreasing monomial code** (arXiv:2608.09727v1, App. A.3,
pp. 60-61). For every `m ≥ 1`, the `m`-fold concatenation of the `[[4,1,2]]_4` code (68), with
coordinates the points of `F_4^m`, has X logical `ev(x_1⋯x_m)` and X-stabilizer space spanned by the
monomials below `x_1⋯x_m` in the lexicographic order `x_m ≻ ⋯ ≻ x_1`; its Z-stabilizer space `𝒢^⊥` is
spanned by the monomials below `x_1²⋯x_m²`, with Z logical `ev(x_1²⋯x_m²)`; and its distances are
`d_X = 3^m`, `d_Z = 2^m`. -/
theorem solution (m : ℕ) (hm : 1 ≤ m) :
    let L : Submodule (BinField 2) ((Fin m → BinField 2) → BinField 2) :=
      concatStab m ⊔ Submodule.span (BinField 2) {concatLogical m}
    let mons : (Fin m → ℕ) → Submodule (BinField 2) ((Fin m → BinField 2) → BinField 2) :=
      fun top => Submodule.span (BinField 2)
        {f | ∃ e : Fin m → ℕ, (∀ i, e i ≤ 3) ∧ LexLt e top ∧ f = evMonVec e}
    concatLogical (F := BinField 2) m = evMonVec (fun _ => 1) ∧
      concatStab (F := BinField 2) m = mons (fun _ => 1) ∧
      orthSpace L = mons (fun _ => 2) ∧
      (IsOrthTo (evMonVec (F := BinField 2) fun _ => 2) (concatStab m) ∧
        ¬ IsOrthTo (evMonVec (F := BinField 2) fun _ => 2) L) ∧
      xDistanceOf L (concatStab m) = 3 ^ m ∧ zDistanceOf L (concatStab m) = 2 ^ m := by
  intro L mons
  have hmons : ∀ top, mons top = C412.monsP m top := fun top => C412.mons_eq top
  refine ⟨C412.logical_eq m, ?_, ?_, ⟨C412.v2_orthS m, C412.v2_notOrthL m⟩, C412.xDist m,
    C412.zDist m⟩
  · rw [hmons]; exact C412.concatStab_eq m
  · rw [hmons]; exact C412.orthL m
