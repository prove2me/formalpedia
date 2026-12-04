-- Prove2me | solution 1 for MinDegST.Chains.main_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:14:02.977981+00:00
-- url     : https://prove2.me/submissions/0a5c0903-7a4b-413b-aad8-28b47c299245

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
import Theorems.hex_93.hex_b2.Thm_MinDegST_Chains_chains_spec
import Theorems.hex_00.hex_01.Thm_MinDegST_Chains_call1_spec
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_div {d a b : ℕ} (hv : (σ a / σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a / σ b))) :
    Runs V (.div d a b) σ Q := ⟨1, _, .div d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-- **Counted loop rule**: register `x` holds the iteration number `m`, register `y` holds `N`,
the body (cost at most `c`) advances `x` by one and keeps `y`. -/
theorem r_count {V x y N c : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (h0 : I 0 σ) (hx : σ x = 0) (hy : σ y = N)
    (hstep : ∀ m < N, ∀ σ, I m σ → σ x = m → σ y = N →
      Runs V body σ (fun k σ' => k ≤ c ∧ I (m + 1) σ' ∧ σ' x = (m + 1 : ℕ) ∧ σ' y = N))
    (hQ : ∀ k σ', k ≤ N * (c + 2) + 1 → I N σ' → σ' x = N → σ' y = N → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  refine r_while (fun σ => ∃ m ≤ N, I m σ ∧ σ x = (m : ℕ) ∧ σ y = N)
    (fun σ => (N - (σ x).toNat) * (c + 2)) ⟨0, by omega, h0, by simpa using hx, hy⟩ ?_ ?_
  · rintro τ ⟨m, hm, hI, hxm, hyN⟩ hlt
    have hmN : m < N := by rw [hxm, hyN] at hlt; exact_mod_cast hlt
    refine r_mono (hstep m hmN τ hI hxm hyN) ?_
    rintro k τ' ⟨hk, hI', hx', hy'⟩
    refine ⟨⟨m + 1, by omega, hI', hx', hy'⟩, ?_⟩
    simp only [hx', hxm, Int.toNat_natCast]
    have e : N - m = (N - (m + 1)) + 1 := by omega
    rw [e, add_mul, one_mul]
    omega
  · rintro k τ ⟨m, hm, hI, hxm, hyN⟩ hnlt hk
    have hmN : m = N := by
      rw [hxm, hyN] at hnlt
      have : ¬ m < N := by exact_mod_cast hnlt
      omega
    subst hmN
    refine hQ k τ ?_ hI hxm hyN
    simp only [hx, Int.toNat_zero, Nat.sub_zero] at hk
    omega

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

theorem Seg.get {σ : Regs} {a x p : ℕ} {I pre post : List ℕ} (h : Seg σ a I)
    (e : I = pre ++ x :: post) (hp : p = a + pre.length) : σ p = (x : ℤ) := by
  subst e hp
  rw [h pre.length (by simp)]
  simp

theorem triples_length (ms : List (ℕ × ℕ × ℕ)) : (triples ms).length = 3 * ms.length := by
  induction ms with
  | nil => rfl
  | cons e t ih =>
    simp only [triples, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem famEnc_length (rg : List (List ℕ)) :
    (famEnc rg).length = 1 + rg.length + (rg.map List.length).sum := by
  have : ∀ l : List (List ℕ), (l.flatMap fun S => S.length :: S).length =
      l.length + (l.map List.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  simp [famEnc, this]; omega

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.L161

open MinDegST.RAM MinDegST.Enc Function

variable {V : ℕ}

theorem r_mulN {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop} {d a b : ℕ} (x y : ℕ) (ha : σ a = x)
    (hb : σ b = y) (hV : x * y ≤ V) (h : Q 1 (update σ d ((x * y : ℕ) : ℤ))) :
    Runs V (.mul d a b) σ Q := by
  refine r_mul ?_ ?_
  · rw [ha, hb, Int.natAbs_mul]; simpa using hV
  · rwa [ha, hb, ← Nat.cast_mul]

theorem r_divN {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop} {d a b : ℕ} (x y : ℕ) (ha : σ a = x)
    (hb : σ b = y) (hV : x / y ≤ V) (h : Q 1 (update σ d ((x / y : ℕ) : ℤ))) :
    Runs V (.div d a b) σ Q := by
  refine r_div ?_ ?_
  · rw [ha, hb, ← Int.natCast_div, Int.natAbs_natCast]; exact hV
  · rwa [ha, hb, ← Int.natCast_div]

theorem mulN_spec {V d x a b : ℕ} (hdx : d ≠ x) (hb : 1 ≤ b) : ∀ (w : ℕ) {σ : Regs},
    σ d = (a : ℤ) → σ x = (b : ℤ) → a * b ^ w ≤ V →
    Runs V (mulN d x w) σ (fun k σ' => k ≤ w ∧ σ' d = ((a * b ^ w : ℕ) : ℤ) ∧
      ∀ y, y ≠ d → σ' y = σ y) := by
  intro w
  induction w with
  | zero => intro σ hd _ _; exact r_skip ⟨le_rfl, by simpa using hd, fun _ _ => rfl⟩
  | succ w ih =>
    intro σ hd hx hV
    have le : a * b ^ w ≤ a * b ^ (w + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.le_succ _))
    refine r_seq (r_mono (ih hd hx (le_trans le hV)) ?_)
    rintro k σ1 ⟨hk, e, fr⟩
    have e2 : a * b ^ w * b = a * b ^ (w + 1) := by rw [pow_succ, mul_assoc]
    refine r_mulN (a * b ^ w) b e (by rw [fr x (Ne.symm hdx)]; exact hx) (by rw [e2]; exact hV) ?_
    refine ⟨by omega, by rw [update_self, e2], fun y hy => ?_⟩
    rw [update_of_ne hy]; exact fr y hy

theorem copyW_spec {V s d c S D L : ℕ} {σ : Regs} {l : List ℤ} (hs : σ s = (S : ℤ))
    (hd : σ d = (D : ℤ)) (hc : σ c = (L : ℤ)) (h1 : σ 116 = ((1 : ℕ) : ℤ)) (hl : l.length = L)
    (hsrc : ∀ i (h : i < l.length), σ (S + i) = l[i])
    (hreg : s ≠ 140 ∧ s ≠ 141 ∧ s ≠ 142 ∧ d ≠ 140 ∧ d ≠ 141 ∧ d ≠ 142 ∧ c ≠ 140 ∧ c ≠ 141 ∧
      c ≠ 142 ∧ s < 200 ∧ d < 200 ∧ c < 200)
    (hS : 200 ≤ S) (hD : 200 ≤ D) (hdis : S + L ≤ D ∨ D + L ≤ S)
    (hV : S + D + L + 10 ≤ V) (hvals : ∀ z ∈ l, z.natAbs ≤ V) :
    Runs V (copyW s d c) σ (fun k σ' => k ≤ 7 * L + 5 ∧
      (∀ i (h : i < l.length), σ' (D + i) = l[i]) ∧
      (∀ y, y ≠ 140 → y ≠ 141 → y ≠ 142 → (y < D ∨ D + L ≤ y) → σ' y = σ y)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, ls, ld, lc⟩ := hreg
  unfold copyW
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update σ 140 ((0 : ℕ) : ℤ) with hσ1
  refine r_count (N := L) (c := 5)
    (fun m τ => (∀ i (h : i < l.length), i < m → τ (D + i) = l[i]) ∧
      (∀ y, y ≠ 140 → y ≠ 141 → y ≠ 142 → (y < D ∨ D + L ≤ y) → τ y = σ y))
    ⟨fun i _ h => absurd h (Nat.not_lt_zero _), fun y y1 _ _ _ => by rw [hσ1, update_of_ne y1]⟩
    (by rw [hσ1, update_self]; rfl)
    (by rw [hσ1, update_of_ne r7]; exact hc) (fun m hm τ hI t140 tc => ?_)
    (fun k σ' hk hI _ _ => ⟨by omega, fun i hi => hI.1 i hi (by omega), hI.2⟩)
  · obtain ⟨hdone, hfr⟩ := hI
    have keep : ∀ y, y < 200 → y ≠ 140 → y ≠ 141 → y ≠ 142 → τ y = σ y := fun y hy a b c' =>
      hfr y a b c' (Or.inl (by omega))
    have src : τ (S + m) = l[m]'(by omega) := by
      rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
      exact hsrc m (by omega)
    refine r_seq (r_addN S m (by rw [keep s ls r1 r2 r3]; exact hs) t140 (by omega) ?_)
    refine r_seq (r_loadN (S + m) (l[m]'(by omega)) (by rw [update_self])
      (by rw [update_of_ne (by omega)]; exact src) ?_)
    refine r_seq (r_addN D m
      (by rw [update_of_ne r5, update_of_ne r5, keep d ld r4 r5 r6]; exact hd)
      (by rw [update_of_ne (by omega), update_of_ne (by omega)]; exact t140) (by omega) ?_)
    refine r_seq (r_storeN (D + m) (l[m]'(by omega)) (by rw [update_self])
      (by rw [update_of_ne (by omega), update_self]) ?_)
    set τ4 := update (update (update (update τ 141 ((S + m : ℕ) : ℤ)) 141 (l[m]'(by omega))) 142
      ((D + m : ℕ) : ℤ)) (D + m) (l[m]'(by omega)) with hτ4
    have q : ∀ y, y ≠ 141 → y ≠ 142 → y ≠ D + m → τ4 y = τ y := fun y a b c' => by
      rw [hτ4, update_of_ne c', update_of_ne b, update_of_ne a, update_of_ne a]
    have u140 : τ4 140 = (m : ℤ) := by rw [q 140 (by omega) (by omega) (by omega)]; exact t140
    have u116 : τ4 116 = ((1 : ℕ) : ℤ) := by
      rw [q 116 (by omega) (by omega) (by omega), keep 116 (by omega) (by omega) (by omega)
        (by omega)]
      exact h1
    refine r_addN m 1 u140 u116 (by omega) ?_
    refine ⟨by omega, ⟨fun i hi him => ?_, fun y a b c' e => ?_⟩, by rw [update_self], ?_⟩
    · rw [update_of_ne (by omega)]
      by_cases e : i = m
      · subst e; rw [hτ4, update_self]
      · rw [q _ (by omega) (by omega) (by omega)]
        exact hdone i hi (by omega)
    · rw [update_of_ne a, q y b c' (by omega)]
      exact hfr y a b c' e
    · rw [update_of_ne r7, q c r8 r9 (by omega)]
      exact tc

end MinDegST.L161
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.L161

open MinDegST.RAM MinDegST.Enc MinDegST.Chains Function

variable (C : Consts)

variable {C : Consts} {V n k B : ℕ} {es fs : List (ℕ × ℕ)}

theorem DReg.frame {m a : ℕ} {σ σ' : Regs} (h : DReg n m k a B σ)
    (e : ∀ y, 116 ≤ y → y ≤ 124 → σ' y = σ y) : DReg n m k a B σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  constructor <;> (rw [e _ (by omega) (by omega)]; assumption)

theorem loadS_spec {m a : ℕ} {σ : Regs} (h1 : σ 1 = (B : ℤ))
    (hn : σ (B + 1) = (n : ℤ)) (hm : σ (B + 2) = (m : ℤ))
    (hk : σ (B + 3 + 2 * m) = (k : ℤ)) (ha : σ (B + 3 + 2 * m + 1) = (a : ℤ))
    (hB : 200 ≤ B) (han : a ≤ n) (hV : B + 2 * m + n + k + a + 20 ≤ V) :
    Runs V loadS σ (fun t σ' => t ≤ 14 ∧ DReg n m k a B σ' ∧
      ∀ y, (y < 116 ∨ 135 ≤ y) → σ' y = σ y) := by
  unfold loadS
  refine r_seq (r_copy ?_)
  rw [h1]
  refine r_seq (r_constN 1 (by omega) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (B + 1) (n : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hn]) ?_)
  refine r_seq (r_addN (B + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (B + 1 + 1) (m : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne]; exact hm) ?_)
  refine r_seq (r_addN (B + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN m m (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (B + 1 + 1 + 1) (m + m) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (B + 1 + 1 + 1 + (m + m)) (k : ℤ) (by simp (disch := omega) only [update_self])
    (by
      simp (disch := omega) only [update_of_ne]
      rw [show B + 1 + 1 + 1 + (m + m) = B + 3 + 2 * m by omega]; exact hk) ?_)
  refine r_seq (r_addN (B + 1 + 1 + 1 + (m + m)) 1
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (B + 1 + 1 + 1 + (m + m) + 1) (a : ℤ)
    (by simp (disch := omega) only [update_self])
    (by
      simp (disch := omega) only [update_of_ne]
      rw [show B + 1 + 1 + 1 + (m + m) + 1 = B + 3 + 2 * m + 1 by omega]; exact ha) ?_)
  refine r_seq (r_addN (B + 1 + 1 + 1 + (m + m) + 1) 1
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_subN n a (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) han (by omega) ?_
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun y hy => ?_⟩
  any_goals (simp (disch := omega) only [update_of_ne, update_self]; done)
  all_goals (rw [update_of_ne (by omega), update_self]; congr 1; omega)

theorem thetaS_spec {m a : ℕ} {σ : Regs} (h : DReg n m k a B σ) (han : a < n)
    (hV : 20 * n + 20 ≤ V) :
    Runs V thetaS σ (fun t σ' => t ≤ 10 ∧
      σ' 125 = ((min ((10 * n + (n - a) - 1) / (n - a)) n : ℕ) : ℤ) ∧
      ∀ y, y ≠ 125 → y ≠ 133 → σ' y = σ y) := by
  unfold thetaS
  refine r_seq (r_constN 10 (by omega) ?_)
  refine r_seq (r_mulN 10 n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r117]) (by omega) ?_)
  refine r_seq (r_addN (10 * n) (n - a) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r124]) (by omega) ?_)
  refine r_seq (r_subN (10 * n + (n - a)) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) (by omega) ?_)
  have qle : (10 * n + (n - a) - 1) / (n - a) ≤ V :=
    le_trans (Nat.div_le_self _ _) (by omega)
  refine r_seq (r_divN (10 * n + (n - a) - 1) (n - a) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r124]) qle ?_)
  set q := (10 * n + (n - a) - 1) / (n - a) with hq
  set σ1 := update (update (update (update (update σ 133 ((10 : ℕ) : ℤ)) 133 ((10 * n : ℕ) : ℤ))
    133 ((10 * n + (n - a) : ℕ) : ℤ)) 133 ((10 * n + (n - a) - 1 : ℕ) : ℤ)) 125 (q : ℤ) with hσ1
  have e1 : σ1 125 = (q : ℤ) := by rw [hσ1, update_self]
  have e2 : σ1 117 = (n : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, h.r117]
  have fr : ∀ y, y ≠ 125 → y ≠ 133 → σ1 y = σ y := fun y a1 a2 => by
    rw [hσ1, update_of_ne a1, update_of_ne a2, update_of_ne a2, update_of_ne a2, update_of_ne a2]
  clear_value σ1
  refine r_ifle (fun c => ?_) (fun c => ?_)
  · rw [e1, e2] at c
    have : q ≤ n := by exact_mod_cast c
    exact r_skip ⟨by omega, by rw [Nat.min_eq_left this]; exact e1, fr⟩
  · rw [e1, e2] at c
    have : n ≤ q := by
      have : ¬ q ≤ n := fun h => c (by exact_mod_cast h)
      omega
    refine r_copy ⟨by omega, ?_, fun y a1 a2 => ?_⟩
    · rw [update_self, Nat.min_eq_right this]; exact e2
    · rw [update_of_ne a1]; exact fr y a1 a2

theorem DSize.frame {V1 V2 b1 b2 H : ℕ} {σ σ' : Regs} (h : DSize V1 V2 b1 b2 H σ)
    (e : ∀ y, 126 ≤ y → y ≤ 130 → σ' y = σ y) : DSize V1 V2 b1 b2 H σ' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  constructor <;> (rw [e _ (by omega) (by omega)]; assumption)

set_option maxHeartbeats 2000000 in
theorem sizeS_spec {m a L : ℕ} {σ : Regs} (h : DReg n m k a B σ) (hL : σ B = (L : ℤ))
    (hB : 200 ≤ B) {V1 V2 b1 b2 H : ℕ} (e1 : V1 = (2 * n + 4) ^ C.w1 + C.s1)
    (e2 : V2 = (2 * (n + m) + 4) ^ C.w2 + C.s2) (e3 : b1 = B + L + 40) (e4 : b2 = b1 + V1 + 1)
    (e5 : H = b2 + V2 + 1) (hV : H + 4 * n + 4 * m + 20 ≤ V) :
    Runs V (sizeS C) σ (fun t σ' => t ≤ C.w1 + C.w2 + 30 ∧ DSize V1 V2 b1 b2 H σ' ∧
      ∀ y, y ≠ 127 → (y < 126 ∨ 140 ≤ y) → σ' y = σ y) := by
  have le1 : (2 * n + 4) ^ C.w1 ≤ V := by omega
  have le2 : (2 * (n + m) + 4) ^ C.w2 ≤ V := by omega
  have s1le : C.s1 ≤ V := by omega
  have s2le : C.s2 ≤ V := by omega
  unfold sizeS
  refine r_seq (r_constN 4 (by omega) ?_)
  refine r_seq (r_addN n n (by simp (disch := omega) only [update_of_ne, h.r117])
    (by simp (disch := omega) only [update_of_ne, h.r117]) (by omega) ?_)
  refine r_seq (r_addN (n + n) 4 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_constN 1 (by omega) ?_)
  set σ1 := update (update (update (update σ 133 ((4 : ℕ) : ℤ)) 134 ((n + n : ℕ) : ℤ)) 134
    ((n + n + 4 : ℕ) : ℤ)) 127 ((1 : ℕ) : ℤ) with hσ1
  have a127 : σ1 127 = ((1 : ℕ) : ℤ) := by rw [hσ1, update_self]
  have a134 : σ1 134 = ((2 * n + 4 : ℕ) : ℤ) := by
    rw [hσ1, update_of_ne (by omega), update_self]; congr 1; omega
  have fr1 : ∀ y, y ≠ 127 → y ≠ 133 → y ≠ 134 → σ1 y = σ y := fun y a1 a2 a3 => by
    rw [hσ1, update_of_ne a1, update_of_ne a3, update_of_ne a3, update_of_ne a2]
  clear_value σ1
  refine r_seq (r_mono (mulN_spec (d := 127) (x := 134) (a := 1) (b := 2 * n + 4) (by omega)
    (by omega) C.w1 a127 a134 (by simpa using le1)) ?_)
  rintro t1 σ2 ⟨ht1, m1, fr2⟩
  rw [one_mul] at m1
  refine r_seq (r_constN C.s1 s1le ?_)
  refine r_seq (r_addN ((2 * n + 4) ^ C.w1) C.s1 (by simp (disch := omega) only [update_of_ne, m1])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  rw [← e1]
  set σ3 := update (update σ2 133 (C.s1 : ℤ)) 127 (V1 : ℤ) with hσ3
  have fr3 : ∀ y, y ≠ 127 → y ≠ 133 → y ≠ 134 → σ3 y = σ y := fun y a1 a2 a3 => by
    rw [hσ3, update_of_ne a1, update_of_ne a2, fr2 y a1, fr1 y a1 a2 a3]
  have b127 : σ3 127 = (V1 : ℤ) := by rw [hσ3, update_self]
  clear_value σ3
  refine r_seq (r_addN n m (by rw [fr3 117 (by omega) (by omega) (by omega)]; exact h.r117)
    (by rw [fr3 118 (by omega) (by omega) (by omega)]; exact h.r118) (by omega) ?_)
  refine r_seq (r_addN (n + m) (n + m) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_constN 4 (by omega) ?_)
  refine r_seq (r_addN (n + m + (n + m)) 4 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_constN 1 (by omega) ?_)
  set σ4 := update (update (update (update (update σ3 134 ((n + m : ℕ) : ℤ)) 134
    ((n + m + (n + m) : ℕ) : ℤ)) 133 ((4 : ℕ) : ℤ)) 134 ((n + m + (n + m) + 4 : ℕ) : ℤ)) 129
    ((1 : ℕ) : ℤ) with hσ4
  have a129 : σ4 129 = ((1 : ℕ) : ℤ) := by rw [hσ4, update_self]
  have a134' : σ4 134 = ((2 * (n + m) + 4 : ℕ) : ℤ) := by
    rw [hσ4, update_of_ne (by omega), update_self]; congr 1; omega
  have fr4 : ∀ y, y ≠ 129 → y ≠ 133 → y ≠ 134 → σ4 y = σ3 y := fun y a1 a2 a3 => by
    rw [hσ4, update_of_ne a1, update_of_ne a3, update_of_ne a2, update_of_ne a3,
      update_of_ne a3]
  clear_value σ4
  refine r_seq (r_mono (mulN_spec (d := 129) (x := 134) (a := 1) (b := 2 * (n + m) + 4) (by omega)
    (by omega) C.w2 a129 a134' (by simpa using le2)) ?_)
  rintro t2 σ5 ⟨ht2, m2, fr5⟩
  rw [one_mul] at m2
  refine r_seq (r_constN C.s2 s2le ?_)
  refine r_seq (r_addN ((2 * (n + m) + 4) ^ C.w2) C.s2
    (by simp (disch := omega) only [update_of_ne, m2])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  rw [← e2]
  set σ6 := update (update σ5 133 (C.s2 : ℤ)) 129 (V2 : ℤ) with hσ6
  have fr6 : ∀ y, y ≠ 127 → y ≠ 129 → y ≠ 133 → y ≠ 134 → σ6 y = σ y := fun y a0 a1 a2 a3 => by
    rw [hσ6, update_of_ne a1, update_of_ne a2, fr5 y a1, fr4 y a1 a2 a3, fr3 y a0 a2 a3]
  have c127 : σ6 127 = (V1 : ℤ) := by
    rw [hσ6, update_of_ne (by omega), update_of_ne (by omega), fr5 127 (by omega),
      fr4 127 (by omega) (by omega) (by omega)]
    exact b127
  have c129 : σ6 129 = (V2 : ℤ) := by rw [hσ6, update_self]
  clear_value σ6
  have c121 : σ6 121 = (B : ℤ) := by
    rw [fr6 121 (by omega) (by omega) (by omega) (by omega)]; exact h.r121
  have cB : σ6 B = (L : ℤ) := by
    rw [fr6 B (by omega) (by omega) (by omega) (by omega)]; exact hL
  have c116 : σ6 116 = ((1 : ℕ) : ℤ) := by
    rw [fr6 116 (by omega) (by omega) (by omega) (by omega)]; exact h.r116
  refine r_seq (r_loadN B (L : ℤ) c121 cB ?_)
  refine r_seq (r_addN B L (by simp (disch := omega) only [update_of_ne, c121])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_constN 40 (by omega) ?_)
  refine r_seq (r_addN (B + L) 40 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  rw [← e3]
  refine r_seq (r_addN b1 V1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, c127]) (by omega) ?_)
  refine r_seq (r_addN (b1 + V1) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, c116]) (by omega) ?_)
  rw [← e4]
  refine r_seq (r_addN b2 V2 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, c129]) (by omega) ?_)
  refine r_addN (b2 + V2) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, c116]) (by omega) ?_
  rw [← e5]
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, fun y a1 a2 => ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, c127]
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, c129]
  · simp (disch := omega) only [update_self]
  · simp (disch := omega) only [update_of_ne]
    exact fr6 y a1 (by omega) (by omega) (by omega)



theorem clockS_spec {m : ℕ} {σ : Regs} (h116 : σ 116 = ((1 : ℕ) : ℤ)) (h117 : σ 117 = (n : ℤ))
    (h118 : σ 118 = (m : ℤ)) (hV : T2 C n m + n + m + 10 ≤ V) :
    Runs V (clockS C) σ (fun t σ' => t ≤ C.e + 8 ∧ σ' 105 = (T2 C n m : ℤ) ∧
      ∀ y, y ≠ 105 → y ≠ 133 → y ≠ 134 → y ≠ 137 → σ' y = σ y) := by
  unfold T2 at hV ⊢
  have le1 : C.N2 * (m + 1) ≤ C.N2 * (m + 1) * (n + 2) ^ C.e :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  unfold clockS
  refine r_seq (r_constN 2 (by omega) ?_)
  refine r_seq (r_addN n 2 (by simp (disch := omega) only [update_of_ne, h117])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_addN m 1 (by simp (disch := omega) only [update_of_ne, h118])
    (by simp (disch := omega) only [update_of_ne, h116]) (by omega) ?_)
  refine r_seq (r_constN C.N2 (by omega) ?_)
  refine r_seq (r_mulN C.N2 (m + 1) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  set σ1 := update (update (update (update (update σ 133 ((2 : ℕ) : ℤ)) 134 ((n + 2 : ℕ) : ℤ))
    137 ((m + 1 : ℕ) : ℤ)) 133 (C.N2 : ℤ)) 105 ((C.N2 * (m + 1) : ℕ) : ℤ) with hσ1
  have a105 : σ1 105 = ((C.N2 * (m + 1) : ℕ) : ℤ) := by rw [hσ1, update_self]
  have a134 : σ1 134 = ((n + 2 : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have a133 : σ1 133 = (C.N2 : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have fr1 : ∀ y, y ≠ 105 → y ≠ 133 → y ≠ 134 → y ≠ 137 → σ1 y = σ y := by
    intro y a1 a2 a3 a4
    rw [hσ1]
    repeat rw [update_of_ne (by omega)]
  clear hσ1
  clear_value σ1
  refine r_seq (r_mono (mulN_spec (V := V) (d := 105) (x := 134) (by omega) (by omega) C.e a105
    a134 (by omega)) ?_)
  rintro t2 σ2 ⟨ht2, m2, fr2⟩
  refine r_addN (C.N2 * (m + 1) * (n + 2) ^ C.e) C.N2 m2
    (by rw [fr2 133 (by omega)]; exact a133) (by omega) ?_
  refine ⟨by omega, by rw [update_self], fun y a1 a2 a3 a4 => ?_⟩
  rw [update_of_ne a1, fr2 y a1, fr1 y a1 a2 a3 a4]

theorem call2P_spec {m a V1 V2 b1 b2 H : ℕ} {σ : Regs} 
    (h : DReg n m k a B σ) (hs : DSize V1 V2 b1 b2 H σ) {I ml : List ℕ}
    (h0 : σ B = (I.length : ℤ)) (hI : Seg σ (B + 1) I) (h1 : σ b1 = (ml.length : ℤ))
    (hml : Seg σ (b1 + 1) ml)
    (lenW : I.length + ml.length ≤ V2)
    (hz : ∀ y, b2 ≤ y → σ y = 0) (hB : 200 ≤ B) (hBb : B + I.length < b1)
    (hbb : b1 + ml.length < b2) (hmlV : ml.length ≤ V1) (hIV : ∀ x ∈ I, x ≤ V)
    (hmlv : ∀ x ∈ ml, x ≤ V)
    (hV : 2 * b2 + V2 * V2 + 2 * V2 + V1 + 2 + T2 C n m + n + m + I.length + 20 ≤ V) :
    Runs V (call2P C) σ (fun t σ' => t ≤ 7 * I.length + 7 * ml.length + C.e + 30 ∧
      σ' 100 = (b2 : ℤ) ∧ σ' 106 = (V2 : ℤ) ∧ σ' 105 = (T2 C n m : ℤ) ∧
      σ' b2 = (((I ++ ml).length : ℕ) : ℤ) ∧ Seg σ' (b2 + 1) (I ++ ml) ∧
      (∀ j, (I ++ ml).length < j → j ≤ V2 → σ' (b2 + j) = 0) ∧
      (∀ y, (y < 100 ∨ 116 ≤ y) → (y < 133 ∨ 143 ≤ y) → (y < b2 ∨ b2 + V2 < y) → σ' y = σ y)):= by
  have V2sq : V2 ≤ V2 * V2 := Nat.le_mul_self _
  unfold call2P
  refine r_seq (r_loadN B (I.length : ℤ) h.r121 h0 ?_)
  refine r_seq (r_loadN b1 (ml.length : ℤ) (by simp (disch := omega) only [update_of_ne, hs.r126])
    (by simp (disch := omega) only [update_of_ne, h1]) ?_)
  refine r_seq (r_addN I.length ml.length (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_storeN b2 ((I.length + ml.length : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, hs.r128])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, h.r121])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  refine r_seq (r_addN b2 1 (by simp (disch := omega) only [update_of_ne, hs.r128])
    (by simp (disch := omega) only [update_of_ne, h.r116]) (by omega) ?_)
  set σ1 := update (update (update (update (update (update σ 135 (I.length : ℤ)) 138
    (ml.length : ℤ)) 133 ((I.length + ml.length : ℕ) : ℤ)) b2 ((I.length + ml.length : ℕ) : ℤ))
    136 ((B + 1 : ℕ) : ℤ)) 137 ((b2 + 1 : ℕ) : ℤ) with hσ1
  have g0 : σ1 b2 = ((I.length + ml.length : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g135 : σ1 135 = (I.length : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g138 : σ1 138 = (ml.length : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g136 : σ1 136 = ((B + 1 : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g137 : σ1 137 = ((b2 + 1 : ℕ) : ℤ) := by rw [hσ1, update_self]
  have fr1 : ∀ y, y ≠ 133 → y ≠ 135 → y ≠ 136 → y ≠ 137 → y ≠ 138 → y ≠ b2 → σ1 y = σ y := by
    intro y a1 a2 a3 a4 a5 a6
    rw [hσ1]
    repeat rw [update_of_ne (by omega)]
  clear hσ1
  clear_value σ1
  have zv : ∀ l : List ℕ, (∀ x ∈ l, x ≤ V) → ∀ x ∈ Z l, x.natAbs ≤ V := by
    intro l hl x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    have := hl v hv
    simp only [Int.natAbs_natCast]; omega
  refine r_seq (r_mono (copyW_spec (V := V) (s := 136) (d := 137) (c := 135)
    (S := B + 1) (D := b2 + 1) (L := I.length) (σ := σ1) (l := Z I) g136 g137 g135
    (by rw [fr1 116 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r116)
    (by simp) (fun i hi => by
      rw [List.length_map] at hi
      rw [fr1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hI i hi,
        List.getElem_map])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (zv I hIV)) ?_)
  rintro t2 σ2 ⟨ht2, cp, fr2⟩
  have fr2' : ∀ y, y ≠ 140 → y ≠ 141 → y ≠ 142 → (y < b2 + 1 ∨ b2 + 1 + I.length ≤ y) →
    σ2 y = σ1 y := fr2
  have k2 : ∀ y, (y < 133 ∨ 143 ≤ y) → y < b2 → σ2 y = σ y := fun y a1 a2 => by
    rw [fr2' y (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have e116 : σ2 116 = ((1 : ℕ) : ℤ) := by rw [k2 116 (by omega) (by omega)]; exact h.r116
  have e126 : σ2 126 = (b1 : ℤ) := by rw [k2 126 (by omega) (by omega)]; exact hs.r126
  have e137 : σ2 137 = ((b2 + 1 : ℕ) : ℤ) := by
    rw [fr2' 137 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact g137
  have e135 : σ2 135 = (I.length : ℤ) := by
    rw [fr2' 135 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact g135
  have e138 : σ2 138 = (ml.length : ℤ) := by
    rw [fr2' 138 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact g138
  refine r_seq (r_addN b1 1 e126 e116 (by omega) ?_)
  refine r_seq (r_addN (b2 + 1) I.length (by simp (disch := omega) only [update_of_ne, e137])
    (by simp (disch := omega) only [update_of_ne, e135]) (by omega) ?_)
  set σ3 := update (update σ2 136 ((b1 + 1 : ℕ) : ℤ)) 137 ((b2 + 1 + I.length : ℕ) : ℤ) with hσ3
  have h136 : σ3 136 = ((b1 + 1 : ℕ) : ℤ) := by
    rw [hσ3, update_of_ne (by omega), update_self]
  have h137 : σ3 137 = ((b2 + 1 + I.length : ℕ) : ℤ) := by rw [hσ3, update_self]
  have fr3 : ∀ y, y ≠ 136 → y ≠ 137 → σ3 y = σ2 y := fun y a1 a2 => by
    rw [hσ3, update_of_ne a2, update_of_ne a1]
  clear hσ3
  clear_value σ3
  refine r_seq (r_mono (copyW_spec (V := V) (s := 136) (d := 137) (c := 138)
    (S := b1 + 1) (D := b2 + 1 + I.length) (L := ml.length) (σ := σ3) (l := Z ml) h136 h137
    (by rw [fr3 138 (by omega) (by omega)]; exact e138)
    (by rw [fr3 116 (by omega) (by omega)]; exact e116)
    (by simp) (fun i hi => by
      rw [List.length_map] at hi
      rw [fr3 _ (by omega) (by omega), k2 _ (by omega) (by omega), hml i hi, List.getElem_map])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (zv ml hmlv)) ?_)
  rintro t3 σ4 ⟨ht3, cp2, fr4⟩
  have k4 : ∀ y, (y < 133 ∨ 143 ≤ y) → y < b2 → σ4 y = σ y := fun y a1 a2 => by
    rw [fr4 y (by omega) (by omega) (by omega) (Or.inl (by omega)), fr3 y (by omega) (by omega),
      k2 y a1 a2]
  refine r_seq (r_copy ?_)
  rw [k4 128 (by omega) (by omega), hs.r128]
  refine r_seq (r_copy ?_)
  rw [show update σ4 100 (b2 : ℤ) 129 = (V2 : ℤ) by
    rw [update_of_ne (by omega), k4 129 (by omega) (by omega)]; exact hs.r129]
  set σ5 := update (update σ4 100 (b2 : ℤ)) 106 (V2 : ℤ) with hσ5
  have h100 : σ5 100 = (b2 : ℤ) := by rw [hσ5, update_of_ne (by omega), update_self]
  have h106 : σ5 106 = (V2 : ℤ) := by rw [hσ5, update_self]
  have fr5 : ∀ y, y ≠ 100 → y ≠ 106 → σ5 y = σ4 y := fun y a1 a2 => by
    rw [hσ5, update_of_ne a2, update_of_ne a1]
  clear hσ5
  clear_value σ5
  refine r_mono (clockS_spec (C := C) (V := V) (n := n) (m := m)
    (by rw [fr5 116 (by omega) (by omega), k4 116 (by omega) (by omega)]; exact h.r116)
    (by rw [fr5 117 (by omega) (by omega), k4 117 (by omega) (by omega)]; exact h.r117)
    (by rw [fr5 118 (by omega) (by omega), k4 118 (by omega) (by omega)]; exact h.r118)
    (by omega)) ?_
  rintro t4 σ6 ⟨ht4, h105, fr6⟩
  have blk : ∀ y, b2 ≤ y → σ6 y = σ4 y := fun y a => by
    rw [fr6 y (by omega) (by omega) (by omega) (by omega), fr5 y (by omega) (by omega)]
  refine ⟨by omega, by rw [fr6 100 (by omega) (by omega) (by omega) (by omega)]; exact h100,
    by rw [fr6 106 (by omega) (by omega) (by omega) (by omega)]; exact h106, h105, ?_, ?_, ?_, ?_⟩
  · rw [blk _ le_rfl, fr4 _ (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr3 _ (by omega) (by omega), fr2' _ (by omega) (by omega) (by omega) (Or.inl (by omega)), g0,
      List.length_append]
  · intro i hi
    rw [List.length_append] at hi
    rw [blk _ (by omega)]
    by_cases c : i < I.length
    · rw [fr4 _ (by omega) (by omega) (by omega) (Or.inl (by omega)), fr3 _ (by omega) (by omega),
        cp i (by simpa using c), List.getElem_append_left c, List.getElem_map]
    · have := cp2 (i - I.length) (by simp; omega)
      rw [List.getElem_map] at this
      rw [List.getElem_append_right (by omega),
        show b2 + 1 + i = b2 + 1 + I.length + (i - I.length) by omega]
      exact this
  · intro j hj hj2
    rw [List.length_append] at hj
    rw [blk _ (by omega), fr4 _ (by omega) (by omega) (by omega) (Or.inr (by omega)),
      fr3 _ (by omega) (by omega), fr2' _ (by omega) (by omega) (by omega) (Or.inr (by omega)),
      fr1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hz _ (by omega)
  · intro y a1 a2 a3
    rw [fr6 y (by omega) (by omega) (by omega) (by omega), fr5 y (by omega) (by omega),
      fr4 y (by omega) (by omega) (by omega) (by omega), fr3 y (by omega) (by omega),
      fr2' y (by omega) (by omega) (by omega) (by omega),
      fr1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem call2_spec {m a V1 V2 b1 b2 H : ℕ} {σ : Regs} {Bd len : ℕ} {Good : List ℤ → Prop}
    (h : DReg n m k a B σ) (hs : DSize V1 V2 b1 b2 H σ) {I ml : List ℕ}
    (h0 : σ B = (I.length : ℤ)) (hI : Seg σ (B + 1) I) (h1 : σ b1 = (ml.length : ℤ))
    (hml : Seg σ (b1 + 1) ml)
    (s : CallSpec C.c6 len V2 (T2 C n m) (I ++ ml) Bd Good)
    (hz : ∀ y, b2 ≤ y → σ y = 0) (hB : 200 ≤ B) (hBb : B + I.length < b1)
    (hbb : b1 + ml.length < b2) (hmlV : ml.length ≤ V1) (hIV : ∀ x ∈ I, x ≤ V)
    (hmlv : ∀ x ∈ ml, x ≤ V)
    (hV : 2 * b2 + V2 * V2 + 2 * V2 + V1 + 2 + T2 C n m + n + m + I.length + 20 ≤ V) :
    Runs V (call2S C) σ (fun t σ' =>
      t ≤ (4 * len + 48) * (Bd + 1) + 5 +
        (7 * I.length + 7 * ml.length + C.e + 30) ∧
      (∀ y, (y < 100 ∨ 116 ≤ y) → (y < 133 ∨ 143 ≤ y) → (y < b2 ∨ b2 + V2 < y) → σ' y = σ y) ∧
      ∃ out : List ℤ, Good out ∧ ∀ l : List ℕ, out = Z l → l ≠ [] →
        σ' b2 = (l.length : ℤ) ∧ Seg σ' (b2 + 1) l ∧ l.length ≤ V2 ∧ (∀ x ∈ l, x ≤ V2)) := by
  have lenW := s.lenle
  rw [List.length_append] at lenW
  have V2sq : V2 ≤ V2 * V2 := Nat.le_mul_self _
  unfold call2S
  refine r_seq (r_mono (call2P_spec (C := C) h hs h0 hI h1 hml lenW hz hB hBb hbb hmlV hIV hmlv
    hV) ?_)
  rintro t1 σ1 ⟨ht1, h100, h106, h105, hb0, hbI, hbz, hfr⟩
  refine r_mono (s.run b2 V _ h100 h106 h105 (by omega) (by omega)
    (by omega) hb0 hbI hbz) ?_
  rintro t2 σ2 ⟨ht2, fr2, out⟩
  refine ⟨?_, fun y a1 a2 a3 => ?_, out⟩
  · omega
  · rw [fr2 y (by omega) a3, hfr y a1 a2 a3]

theorem incS_spec {H : ℕ} : ∀ (c : ℕ) {σ : Regs}, c ≤ 11 → σ 20 = (H : ℤ) → σ 117 = (n : ℤ) →
    H + 11 * n ≤ V → Runs V (incS c) σ (fun t σ' => t ≤ c ∧
      (∀ i ≤ c, σ' (20 + i) = ((H + i * n : ℕ) : ℤ)) ∧
      ∀ y, (y < 21 ∨ 21 + c ≤ y) → σ' y = σ y) := by
  intro c
  induction c with
  | zero =>
    intro σ _ h _ _
    refine r_skip ⟨le_rfl, fun i hi => ?_, fun _ _ => rfl⟩
    have : i = 0 := by omega
    subst this
    simpa using h
  | succ c ih =>
    intro σ hc h20 h117 hV
    refine r_seq (r_mono (ih (by omega) h20 h117 hV) ?_)
    rintro t σ1 ⟨ht, v, fr⟩
    have e : H + c * n + n = H + (c + 1) * n := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
    have le : (c + 1) * n ≤ 11 * n := Nat.mul_le_mul_right _ hc
    refine r_addN (H + c * n) n (v c le_rfl) (by rw [fr 117 (by omega)]; exact h117) (by omega) ?_
    refine ⟨by omega, fun i hi => ?_, fun y hy => ?_⟩
    · by_cases ci : i = c + 1
      · subst ci
        rw [show 20 + (c + 1) = 21 + c by omega, update_self, e]
      · rw [update_of_ne (by omega)]; exact v i (by omega)
    · rw [update_of_ne (by omega)]; exact fr y (by omega)

theorem regsA_spec {m a H : ℕ} {σ : Regs} (h : DReg n m k a B σ) (h130 : σ 130 = (H : ℤ))
    (hV : 12 * n + 12 ≤ V) :
    Runs V regsA σ (fun t σ' => t ≤ 12 ∧ σ' 10 = ((1 : ℕ) : ℤ) ∧ σ' 11 = ((0 : ℕ) : ℤ) ∧
      σ' 12 = ((2 : ℕ) : ℤ) ∧ σ' 13 = (n : ℤ) ∧ σ' 14 = (k : ℤ) ∧ σ' 15 = ((12 * n : ℕ) : ℤ) ∧
      σ' 16 = (m : ℤ) ∧ σ' 17 = ((B + 3 : ℕ) : ℤ) ∧ σ' 18 = ((B + 3 + 2 * m + 2 : ℕ) : ℤ) ∧
      σ' 19 = (a : ℤ) ∧ σ' 20 = (H : ℤ) ∧ ∀ y, (y < 10 ∨ 21 ≤ y) → y ≠ 133 → σ' y = σ y) := by
  unfold regsA
  refine r_seq (r_constN 1 (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_constN 2 (by omega) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_constN 12 (by omega) ?_)
  refine r_seq (r_mulN 12 n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r117]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_copy ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y a1 a2 => ?_⟩
  all_goals (simp (disch := omega) only [update_of_ne, update_self, h.r117, h.r118, h.r119,
    h.r120, h.r122, h.r123, h130])

theorem regsB_spec {b1 b2 X : ℕ} {σ : Regs} (h116 : σ 116 = ((1 : ℕ) : ℤ))
    (h117 : σ 117 = (n : ℤ)) (h31 : σ 31 = (X : ℤ)) (h126 : σ 126 = (b1 : ℤ))
    (h128 : σ 128 = (b2 : ℤ)) (hV : X + b1 + b2 + 7 * n + 10 ≤ V) :
    Runs V regsB σ (fun t σ' => t ≤ 8 ∧ σ' 32 = ((X + 2 * n : ℕ) : ℤ) ∧
      σ' 33 = ((X + 4 * n : ℕ) : ℤ) ∧ σ' 34 = ((X + 7 * n : ℕ) : ℤ) ∧
      σ' 35 = ((b1 + 1 : ℕ) : ℤ) ∧ σ' 36 = ((b2 + 1 : ℕ) : ℤ) ∧
      ∀ y, (y < 32 ∨ 37 ≤ y) → y ≠ 133 → σ' y = σ y) := by
  unfold regsB
  refine r_seq (r_addN n n h117 h117 (by omega) ?_)
  refine r_seq (r_addN X (n + n) (by simp (disch := omega) only [update_of_ne, h31])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_addN (X + (n + n)) (n + n) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (X + (n + n) + (n + n)) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h117]) (by omega) ?_)
  refine r_seq (r_addN (X + (n + n) + (n + n) + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h117]) (by omega) ?_)
  refine r_seq (r_addN (X + (n + n) + (n + n) + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h117]) (by omega) ?_)
  refine r_seq (r_addN b1 1 (by simp (disch := omega) only [update_of_ne, h126])
    (by simp (disch := omega) only [update_of_ne, h116]) (by omega) ?_)
  refine r_addN b2 1 (by simp (disch := omega) only [update_of_ne, h128])
    (by simp (disch := omega) only [update_of_ne, h116]) (by omega) ?_
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun y a1 a2 => ?_⟩
  all_goals (simp (disch := omega) only [update_of_ne, update_self])
  all_goals (congr 1; omega)

theorem regsC_spec {m P : ℕ} {σ : Regs} (h117 : σ 117 = (n : ℤ)) (h118 : σ 118 = (m : ℤ))
    (h34 : σ 34 = (P : ℤ)) (hV : P + 200 * (n + m) + 210 ≤ V) :
    Runs V regsC σ (fun t σ' => t ≤ 7 ∧ σ' 131 = ((P + 100 * (n + m) + 100 : ℕ) : ℤ) ∧
      σ' 37 = ((P + 200 * (n + m) + 200 : ℕ) : ℤ) ∧
      ∀ y, y ≠ 37 → (y < 131 ∨ 135 ≤ y) → σ' y = σ y) := by
  unfold regsC
  refine r_seq (r_constN 100 (by omega) ?_)
  refine r_seq (r_addN n m (by simp (disch := omega) only [update_of_ne, h117])
    (by simp (disch := omega) only [update_of_ne, h118]) (by omega) ?_)
  refine r_seq (r_mulN 100 (n + m) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_addN P (100 * (n + m)) (by simp (disch := omega) only [update_of_ne, h34])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_addN (P + 100 * (n + m)) 100 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (P + 100 * (n + m) + 100) (100 * (n + m))
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_addN (P + 100 * (n + m) + 100 + 100 * (n + m)) 100
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_
  refine ⟨by omega, ?_, ?_, fun y a1 a2 => ?_⟩
  all_goals (simp (disch := omega) only [update_of_ne, update_self])
  congr 1; omega

structure DRegs (n k m a B b1 b2 H : ℕ) (σ : Regs) : Prop where
  c : Regs0 n k m H σ
  r17 : σ 17 = ((B + 3 : ℕ) : ℤ)
  r18 : σ 18 = ((B + 3 + 2 * m + 2 : ℕ) : ℤ)
  r19 : σ 19 = (a : ℤ)
  r34 : σ 34 = ((H + 18 * n : ℕ) : ℤ)
  r35 : σ 35 = ((b1 + 1 : ℕ) : ℤ)
  r36 : σ 36 = ((b2 + 1 : ℕ) : ℤ)
  r37 : σ 37 = ((H + 18 * n + 200 * (n + m) + 200 : ℕ) : ℤ)
  r131 : σ 131 = ((H + 18 * n + 100 * (n + m) + 100 : ℕ) : ℤ)

theorem regsS_spec {m a V1 V2 b1 b2 H : ℕ} {σ : Regs} (h : DReg n m k a B σ)
    (hs : DSize V1 V2 b1 b2 H σ) (hV : H + b1 + b2 + 218 * n + 200 * m + 300 ≤ V) :
    Runs V regsS σ (fun t σ' => t ≤ 40 ∧ DRegs n k m a B b1 b2 H σ' ∧
      ∀ y, (y < 10 ∨ 38 ≤ y) → (y < 131 ∨ 135 ≤ y) → σ' y = σ y) := by
  unfold regsS
  refine r_seq (r_mono (regsA_spec h hs.r130 (by omega)) ?_)
  rintro t1 σ1 ⟨ht1, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, fr1⟩
  have e117 : σ1 117 = (n : ℤ) := by rw [fr1 117 (by omega) (by omega)]; exact h.r117
  refine r_seq (r_mono (incS_spec (H := H) (n := n) 11 le_rfl a20 e117 (by omega)) ?_)
  rintro t2 σ2 ⟨ht2, v, fr2⟩
  have k2 : ∀ y, 38 ≤ y → y ≠ 133 → σ2 y = σ y := fun y a1 a2 => by
    rw [fr2 y (by omega), fr1 y (by omega) a2]
  have a31 : σ2 31 = ((H + 11 * n : ℕ) : ℤ) := v 11 le_rfl
  refine r_seq (r_mono (regsB_spec (V := V) (n := n) (X := H + 11 * n) (b1 := b1) (b2 := b2)
    (by rw [k2 116 (by omega) (by omega)]; exact h.r116)
    (by rw [k2 117 (by omega) (by omega)]; exact h.r117) a31
    (by rw [k2 126 (by omega) (by omega)]; exact hs.r126)
    (by rw [k2 128 (by omega) (by omega)]; exact hs.r128) (by omega)) ?_)
  rintro t3 σ3 ⟨ht3, b32, b33, b34, b35, b36, fr3⟩
  have e34 : σ3 34 = ((H + 18 * n : ℕ) : ℤ) := by rw [b34]; congr 1; omega
  refine r_mono (regsC_spec (V := V) (n := n) (m := m) (P := H + 18 * n)
    (by rw [fr3 117 (by omega) (by omega), k2 117 (by omega) (by omega)]; exact h.r117)
    (by rw [fr3 118 (by omega) (by omega), k2 118 (by omega) (by omega)]; exact h.r118) e34
    (by omega)) ?_
  rintro t4 σ4 ⟨ht4, c131, c37, fr4⟩
  have low : ∀ y, y < 21 → σ4 y = σ1 y := fun y hy => by
    rw [fr4 y (by omega) (by omega), fr3 y (by omega) (by omega), fr2 y (by omega)]
  have mid : ∀ i, i ≤ 11 → σ4 (20 + i) = ((H + i * n : ℕ) : ℤ) := fun i hi => by
    rw [fr4 _ (by omega) (by omega), fr3 _ (by omega) (by omega)]; exact v i hi
  have up : ∀ y, 32 ≤ y → y ≤ 36 → σ4 y = σ3 y := fun y a1 a2 =>
    fr4 y (by omega) (by omega)
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, c37, c131⟩, fun y a1 a2 => ?_⟩
  · refine ⟨by rw [low 10 (by omega)]; exact a10, by rw [low 11 (by omega)]; exact a11,
      by rw [low 12 (by omega)]; exact a12, by rw [low 13 (by omega)]; exact a13,
      by rw [low 14 (by omega)]; exact a14, by rw [low 15 (by omega)]; exact a15,
      by rw [low 16 (by omega)]; exact a16, by rw [low 20 (by omega)]; exact a20,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mid 1 (by omega), one_mul]
    · exact mid 2 (by omega)
    · exact mid 3 (by omega)
    · exact mid 4 (by omega)
    · exact mid 5 (by omega)
    · exact mid 6 (by omega)
    · exact mid 7 (by omega)
    · exact mid 8 (by omega)
    · exact mid 9 (by omega)
    · exact mid 10 (by omega)
    · exact mid 11 (by omega)
    · rw [up 32 (by omega) (by omega), b32]; congr 1; omega
    · rw [up 33 (by omega) (by omega), b33]; congr 1; omega
  · rw [low 17 (by omega)]; exact a17
  · rw [low 18 (by omega)]; exact a18
  · rw [low 19 (by omega)]; exact a19
  · rw [up 34 (by omega) (by omega)]; exact e34
  · rw [up 35 (by omega) (by omega)]; exact b35
  · rw [up 36 (by omega) (by omega)]; exact b36
  · rw [fr4 y (by omega) (by omega), fr3 y (by omega) (by omega), fr2 y (by omega),
      fr1 y (by omega) (by omega)]

theorem _root_.MinDegST.Enc.Seg.append_left {σ : Regs} {a : ℕ} {l1 l2 : List ℕ} (h : Seg σ a (l1 ++ l2)) :
    Seg σ a l1 := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

theorem _root_.MinDegST.Enc.Seg.append_right {σ : Regs} {a b : ℕ} {l1 l2 : List ℕ} (h : Seg σ a (l1 ++ l2))
    (e : b = a + l1.length) : Seg σ b l2 := fun i hi => by
  have := h (l1.length + i) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  subst e
  simpa [Nat.add_assoc] using this

set_option maxHeartbeats 2000000 in
theorem assemble_spec {b1 b2 O Oo : ℕ} {σ : Regs} {l1 l2 l3 : List ℕ} (hb : Bounded V σ)
    (h116 : σ 116 = ((1 : ℕ) : ℤ)) (h126 : σ 126 = (b1 : ℤ)) (h128 : σ 128 = (b2 : ℤ))
    (h131 : σ 131 = (Oo : ℤ)) (h37 : σ 37 = (O : ℤ)) (h61 : σ 61 = ((O + l3.length : ℕ) : ℤ))
    (h1 : σ b1 = (l1.length : ℤ)) (s1 : Seg σ (b1 + 1) l1) (h2 : σ b2 = (l2.length : ℤ))
    (s2 : Seg σ (b2 + 1) l2) (s3 : Seg σ O l3) (hb1 : 200 ≤ b1) (h12 : b1 + 1 + l1.length ≤ b2)
    (h2o : b2 + 1 + l2.length ≤ Oo) (hoO : Oo + 1 + l1.length + l2.length + l3.length ≤ O)
    (hlo : l1.length + l2.length + l3.length + 32 < Oo) (hlo' : 64 ≤ Oo)
    (hV : 2 * O + 2 * l3.length + 100 ≤ V) (v1 : ∀ x ∈ l1, x ≤ V) (v2 : ∀ x ∈ l2, x ≤ V)
    (v3 : ∀ x ∈ l3, x ≤ V) :
    Runs V assembleS σ (fun t σ' => t ≤ 13 * (l1.length + l2.length + l3.length) + 200 ∧
      σ' 0 = ((l1.length + l2.length + l3.length : ℕ) : ℤ) ∧
      (∀ i (h : i < (l1 ++ l2 ++ l3).length), σ' (i + 1) = (((l1 ++ l2 ++ l3)[i] : ℕ) : ℤ))) := by
  have zv : ∀ l : List ℕ, (∀ x ∈ l, x ≤ V) → ∀ x ∈ Z l, x.natAbs ≤ V := by
    intro l hl x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simpa using hl v hv
  unfold assembleS
  refine r_seq (r_mono (r_bounded hb (s := assembleP) (Q := fun t σ' =>
    t ≤ 7 * (l1.length + l2.length + l3.length) + 40 ∧ σ' 1 = (Oo : ℤ) ∧
    σ' Oo = ((l1.length + l2.length + l3.length : ℕ) : ℤ) ∧
    (∀ i (h : i < (l1 ++ l2 ++ l3).length),
      σ' (Oo + (i + 1)) = (((l1 ++ l2 ++ l3)[i] : ℕ) : ℤ))) ?_) ?_)
  swap
  · rintro t σ7 ⟨⟨ht, o1, cO, all⟩, bnd7⟩
    refine writeOut_spec σ7 Oo (l1.length + l2.length + l3.length) o1 cO hlo' (by omega) bnd7
      (by omega) _ (fun t4 σ8 ht4 h0 hc => ?_)
    refine ⟨by omega, h0, fun i hi => ?_⟩
    have hi' := hi
    rw [List.length_append, List.length_append] at hi'
    rw [hc (i + 1) (by omega) (by omega)]
    exact all i hi
  unfold assembleP
  refine r_seq (r_loadN b1 (l1.length : ℤ) h126 h1 ?_)
  refine r_seq (r_loadN b2 (l2.length : ℤ) (by simp (disch := omega) only [update_of_ne, h128])
    (by simp (disch := omega) only [update_of_ne, h2]) ?_)
  refine r_seq (r_subN (O + l3.length) O (by simp (disch := omega) only [update_of_ne, h61])
    (by simp (disch := omega) only [update_of_ne, h37]) (by omega) (by omega) ?_)
  rw [Nat.add_sub_cancel_left]
  refine r_seq (r_addN l1.length l2.length (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (l1.length + l2.length) l3.length (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_storeN Oo ((l1.length + l2.length + l3.length : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, h131])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN b1 1 (by simp (disch := omega) only [update_of_ne, h126])
    (by simp (disch := omega) only [update_of_ne, h116]) (by omega) ?_)
  refine r_seq (r_addN Oo 1 (by simp (disch := omega) only [update_of_ne, h131])
    (by simp (disch := omega) only [update_of_ne, h116]) (by omega) ?_)
  set σ1 := update (update (update (update (update (update (update (update σ 135 (l1.length : ℤ))
    138 (l2.length : ℤ)) 139 (l3.length : ℤ)) 133 ((l1.length + l2.length : ℕ) : ℤ)) 133
    ((l1.length + l2.length + l3.length : ℕ) : ℤ)) Oo
    ((l1.length + l2.length + l3.length : ℕ) : ℤ)) 136 ((b1 + 1 : ℕ) : ℤ)) 137
    ((Oo + 1 : ℕ) : ℤ) with hσ1
  have g135 : σ1 135 = (l1.length : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g138 : σ1 138 = (l2.length : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g139 : σ1 139 = (l3.length : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have gO : σ1 Oo = ((l1.length + l2.length + l3.length : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g136 : σ1 136 = ((b1 + 1 : ℕ) : ℤ) := by
    rw [hσ1]; repeat rw [update_of_ne (by omega)]
    rw [update_self]
  have g137 : σ1 137 = ((Oo + 1 : ℕ) : ℤ) := by rw [hσ1, update_self]
  have fr1 : ∀ y, y ≠ 133 → y ≠ 135 → y ≠ 136 → y ≠ 137 → y ≠ 138 → y ≠ 139 → y ≠ Oo →
      σ1 y = σ y := by
    intro y a1 a2 a3 a4 a5 a6 a7
    rw [hσ1]
    repeat rw [update_of_ne (by omega)]
  clear hσ1
  clear_value σ1
  refine r_seq (r_mono (copyW_spec (V := V) (s := 136) (d := 137) (c := 135) (S := b1 + 1)
    (D := Oo + 1) (L := l1.length) (σ := σ1) (l := Z l1) g136 g137 g135
    (by rw [fr1 116 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact h116)
    (by simp) (fun i hi => by
      rw [List.length_map] at hi
      rw [fr1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        s1 i hi, List.getElem_map])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (zv l1 v1)) ?_)
  rintro t1 σ2 ⟨ht1, cp1, fr2⟩
  have k2 : ∀ y, y < b2 + 1 + l2.length → 143 ≤ y → σ2 y = σ y := fun y a1 a2 => by
    rw [fr2 y (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have e2 : ∀ y, 133 ≤ y → y < 140 → σ2 y = σ1 y := fun y a1 a2 =>
    fr2 y (by omega) (by omega) (by omega) (Or.inl (by omega))
  have e116 : σ2 116 = ((1 : ℕ) : ℤ) := by
    rw [fr2 116 (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr1 116 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h116
  have e128 : σ2 128 = (b2 : ℤ) := by
    rw [fr2 128 (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr1 128 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h128
  refine r_seq (r_addN b2 1 e128 e116 (by omega) ?_)
  refine r_seq (r_addN (Oo + 1) l1.length
    (by simp (disch := omega) only [update_of_ne]; rw [e2 137 (by omega) (by omega)]; exact g137)
    (by simp (disch := omega) only [update_of_ne]; rw [e2 135 (by omega) (by omega)]; exact g135)
    (by omega) ?_)
  set σ3 := update (update σ2 136 ((b2 + 1 : ℕ) : ℤ)) 137 ((Oo + 1 + l1.length : ℕ) : ℤ) with hσ3
  have h136 : σ3 136 = ((b2 + 1 : ℕ) : ℤ) := by
    rw [hσ3, update_of_ne (by omega), update_self]
  have h137 : σ3 137 = ((Oo + 1 + l1.length : ℕ) : ℤ) := by rw [hσ3, update_self]
  have fr3 : ∀ y, y ≠ 136 → y ≠ 137 → σ3 y = σ2 y := fun y a1 a2 => by
    rw [hσ3, update_of_ne a2, update_of_ne a1]
  clear hσ3
  clear_value σ3
  refine r_seq (r_mono (copyW_spec (V := V) (s := 136) (d := 137) (c := 138) (S := b2 + 1)
    (D := Oo + 1 + l1.length) (L := l2.length) (σ := σ3) (l := Z l2) h136 h137
    (by rw [fr3 138 (by omega) (by omega), e2 138 (by omega) (by omega)]; exact g138)
    (by rw [fr3 116 (by omega) (by omega)]; exact e116)
    (by simp) (fun i hi => by
      rw [List.length_map] at hi
      rw [fr3 _ (by omega) (by omega), k2 _ (by omega) (by omega), s2 i hi, List.getElem_map])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (zv l2 v2)) ?_)
  rintro t2 σ4 ⟨ht2, cp2, fr4⟩
  have e4 : ∀ y, 133 ≤ y → y < 140 → σ4 y = σ3 y := fun y a1 a2 =>
    fr4 y (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine r_seq (r_addN (Oo + 1 + l1.length) l2.length
    (by rw [e4 137 (by omega) (by omega)]; exact h137)
    (by rw [e4 138 (by omega) (by omega), fr3 138 (by omega) (by omega),
      e2 138 (by omega) (by omega)]; exact g138) (by omega) ?_)
  set σ5 := update σ4 137 ((Oo + 1 + l1.length + l2.length : ℕ) : ℤ) with hσ5
  have fr5 : ∀ y, y ≠ 137 → σ5 y = σ4 y := fun y a => by rw [hσ5, update_of_ne a]
  have i137 : σ5 137 = ((Oo + 1 + l1.length + l2.length : ℕ) : ℤ) := by rw [hσ5, update_self]
  clear hσ5
  clear_value σ5
  have to5 : ∀ y, y ≠ 133 → (y < 135 ∨ 143 ≤ y) → (y < Oo ∨ O ≤ y) → σ5 y = σ y := by
    intro y a1 a2 a3
    rw [fr5 y (by omega), fr4 y (by omega) (by omega) (by omega) (by omega),
      fr3 y (by omega) (by omega), fr2 y (by omega) (by omega) (by omega) (by omega),
      fr1 y a1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have i139 : σ5 139 = (l3.length : ℤ) := by
    rw [fr5 139 (by omega), e4 139 (by omega) (by omega), fr3 139 (by omega) (by omega),
      e2 139 (by omega) (by omega)]
    exact g139
  refine r_seq (r_mono (copyW_spec (V := V) (s := 37) (d := 137) (c := 139) (S := O)
    (D := Oo + 1 + l1.length + l2.length) (L := l3.length) (σ := σ5) (l := Z l3)
    (by rw [to5 37 (by omega) (by omega) (Or.inl (by omega))]; exact h37) i137 i139
    (by rw [to5 116 (by omega) (by omega) (Or.inl (by omega))]; exact h116)
    (by simp) (fun i hi => by
      rw [List.length_map] at hi
      rw [to5 _ (by omega) (by omega) (Or.inr (by omega)), s3 i hi, List.getElem_map])
    (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (zv l3 v3)) ?_)
  rintro t3 σ6 ⟨ht3, cp3, fr6⟩
  refine r_copy ?_
  have f131 : σ6 131 = (Oo : ℤ) := by
    rw [fr6 131 (by omega) (by omega) (by omega) (Or.inl (by omega)),
      to5 131 (by omega) (by omega) (Or.inl (by omega))]
    exact h131
  rw [f131]
  set σ7 := update σ6 1 (Oo : ℤ) with hσ7
  have cO : σ7 Oo = ((l1.length + l2.length + l3.length : ℕ) : ℤ) := by
    rw [hσ7, update_of_ne (by omega), fr6 Oo (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr5 Oo (by omega), fr4 Oo (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fr3 Oo (by omega) (by omega), fr2 Oo (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact gO
  have all : ∀ i (h : i < (l1 ++ l2 ++ l3).length),
      σ7 (Oo + (i + 1)) = (((l1 ++ l2 ++ l3)[i] : ℕ) : ℤ) := by
    intro i hi
    rw [List.length_append, List.length_append] at hi
    rw [hσ7, update_of_ne (by omega)]
    by_cases c1 : i < l1.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left c1,
        fr6 _ (by omega) (by omega) (by omega) (Or.inl (by omega)), fr5 _ (by omega),
        fr4 _ (by omega) (by omega) (by omega) (Or.inl (by omega)), fr3 _ (by omega) (by omega),
        show Oo + (i + 1) = Oo + 1 + i by omega, cp1 i (by simpa using c1), List.getElem_map]
    by_cases c2 : i < l1.length + l2.length
    · have := cp2 (i - l1.length) (by simp; omega)
      rw [List.getElem_map] at this
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
        fr6 _ (by omega) (by omega) (by omega) (Or.inl (by omega)), fr5 _ (by omega),
        show Oo + (i + 1) = Oo + 1 + l1.length + (i - l1.length) by omega]
      exact this
    · have := cp3 (i - (l1.length + l2.length)) (by simp; omega)
      rw [List.getElem_map] at this
      rw [List.getElem_append_right (by simp; omega),
        show Oo + (i + 1) = Oo + 1 + l1.length + l2.length + (i - (l1.length + l2.length)) by omega]
      simp only [List.length_append]
      exact this
  have o1 : σ7 1 = (Oo : ℤ) := by rw [hσ7, update_self]
  clear hσ7
  clear_value σ7
  exact ⟨by omega, o1, cO, all⟩

lemma pairs_len (l : List (ℕ × ℕ)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

set_option maxHeartbeats 2000000 in
theorem _root_.MinDegST.Chains.chk_main_spec (C : Consts) {len3 len6 n k V : ℕ} {es fs : List (ℕ × ℕ)} {B3 B6 : ℕ}
    {Pm : List (ℕ × ℕ × ℕ) → Prop} {Qr : List (ℕ × ℕ × ℕ) → List (List ℕ) → Prop}
    {L B V1 V2 b1 b2 H : ℕ} (z : Sizes C n es.length fs.length L B V1 V2 b1 b2 H)
    (n1 : 1 ≤ n) (kn : k < n) (an : fs.length < n) (nm : n ≤ es.length + 1)
    (esl : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (fsl : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (s3 : CallSpec C.c3 len3 V1 (C.N1 * (n + 1)) ([n, k, thetaOf n fs.length, fs.length] ++ pairs fs) B3
      (fun out => ∃ ms, Pm ms ∧ out = Z (molsL ms)))
    (s6 : ∀ ms, Pm ms → CallSpec C.c6 len6 V2 (T2 C n es.length) (inp n k es fs ++ molsL ms) B6
      (fun out => ∃ rg, Qr ms rg ∧ out = Z (famEnc rg)))
    (hwf : ∀ ms rg, Pm ms → Qr ms rg → CWf ⟨n, k, es, fs, ms, rg⟩)
    (hV : bigV C n es.length k V1 V2 H ≤ V) {σ0 : Regs}
    (z0 : σ0 0 = (L : ℤ))
    (zi : ∀ i (h : i < (inp n k es fs).length), σ0 (i + 1) = (((inp n k es fs)[i] : ℕ) : ℤ))
    (zz : ∀ y, L < y → σ0 y = 0) :
    Runs V (main C) σ0 (fun t σ' =>
      t ≤ (4 * len3 + 48) * (B3 + 1) + (4 * len6 + 48) * (B6 + 1) +
        (5000 * (n + es.length) + C.w1 + C.w2 + C.e + 5000) ∧
      ∃ ms rg reg pc ent po T ord, Pm ms ∧ Qr ms rg ∧
        COut ⟨n, k, es, fs, ms, rg⟩ reg pc ent po T ord ∧
        ∃ out : List ℕ,
          out = molsL ms ++ famEnc rg ++ chainsOut ⟨n, k, es, fs, ms, rg⟩ reg ent T ord ∧
          σ' 0 = (out.length : ℤ) ∧ ∀ i (h : i < out.length), σ' (i + 1) = (out[i] : ℤ)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = es.length := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = fs.length := ⟨_, rfl⟩
  rw [← hm] at z nm s6 hV ⊢
  rw [← ha] at z an s3
  obtain ⟨eL, eB, ez1, ez2, ez3, ez4, ez5⟩ := z
  unfold bigV at hV
  set I := inp n k es fs with hI
  have Il : I.length = L := by
    rw [hI, eL, hm, ha]
    simp [inp, pairs_len]; omega
  have HV : 4 * H ≤ V := by omega
  have hbH : b2 + V2 + 1 = H := ez5.symm
  have h12 : b1 + V1 + 1 = b2 := ez4.symm
  have Iv : ∀ x ∈ I, x ≤ n + m + k := by
    intro x hx
    rw [hI] at hx
    unfold inp pairs at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hx
    rcases hx with (((h | h) | ⟨e, he, h⟩) | h | h) | ⟨e, he, h⟩
    · omega
    · omega
    · have := esl e he; omega
    · omega
    · omega
    · have := fsl e he; omega
  -- relocation
  change ∀ i (h : i < I.length), σ0 (i + 1) = (I[i] : ℤ) at zi
  have z2 : σ0 2 = (m : ℤ) := by
    have h : 1 < I.length := by omega
    have := zi 1 h
    rw [this]
    congr 1
    simp [hI, inp, hm]
  have bnd0 : Bounded V σ0 := by
    intro j
    rcases j with _ | j
    · rw [z0]; simp; omega
    · by_cases hj : j < I.length
      · rw [zi j hj]
        have := Iv _ (List.getElem_mem hj)
        simp; omega
      · rw [zz _ (by omega)]; simp
  unfold main
  refine r_seq ?_
  refine relocate_spec σ0 L m (by omega) z0 z2 bnd0 (by omega) _
    (fun t0 σ1 B' ht0 hB' r0 r1 rcp rz bnd1 => ?_)
  have BB : B' = B := by omega
  rw [BB] at r1 rcp rz
  clear hB' BB B'
  have B200 : 200 ≤ B := by omega
  have rL : σ1 B = (L : ℤ) := by
    have := rcp 0 (Or.inl (Nat.zero_le _))
    rwa [Nat.add_zero, z0] at this
  have rI : Seg σ1 (B + 1) I := by
    intro i hi
    rw [show B + 1 + i = B + (i + 1) by omega, rcp (i + 1) (Or.inl (by omega))]
    exact zi i hi
  have rzero : ∀ y, B + L + 32 ≤ y → σ1 y = 0 := fun y hy => rz y hy (zz y (by omega))
  have Isplit : I = [n, m] ++ pairs es ++ [k, a] ++ pairs fs := by rw [hI, hm, ha]; rfl
  have pl := pairs_len es
  have pf := pairs_len fs
  rw [← hm] at pl
  rw [← ha] at pf
  have rn : σ1 (B + 1) = (n : ℤ) :=
    rI.get (pre := []) (x := n) (post := [m] ++ pairs es ++ [k, a] ++ pairs fs)
      (by rw [Isplit]; simp) (by simp)
  have rm : σ1 (B + 2) = (m : ℤ) :=
    rI.get (pre := [n]) (x := m) (post := pairs es ++ [k, a] ++ pairs fs)
      (by rw [Isplit]; simp) (by simp)
  have rk : σ1 (B + 3 + 2 * m) = (k : ℤ) :=
    rI.get (pre := [n, m] ++ pairs es) (x := k) (post := [a] ++ pairs fs)
      (by rw [Isplit]; simp) (by simp [pl]; omega)
  have ra : σ1 (B + 3 + 2 * m + 1) = (a : ℤ) :=
    rI.get (pre := [n, m] ++ pairs es ++ [k]) (x := a) (post := pairs fs)
      (by rw [Isplit]; simp) (by simp [pl]; omega)
  have res : Seg σ1 (B + 3) (pairs es) := by
    have h := rI
    rw [Isplit] at h
    exact h.append_left.append_left.append_right (by simp)
  have rfs : Seg σ1 (B + 3 + 2 * m + 2) (pairs fs) := by
    have h := rI
    rw [Isplit] at h
    exact h.append_right (by simp [pl]; omega)
  -- load
  refine r_seq (r_mono (r_bounded bnd1 (loadS_spec (V := V) (B := B) (n := n) (k := k) (m := m)
    (a := a) r1 rn rm rk ra B200 an.le (by omega))) ?_)
  rintro t1 σ2 ⟨⟨ht1, dr2, fr2⟩, bnd2⟩
  have k2 : ∀ y, 200 ≤ y → σ2 y = σ1 y := fun y hy => fr2 y (Or.inr (by omega))
  refine r_seq (r_mono (r_bounded bnd2 (thetaS_spec (V := V) dr2 an (by omega))) ?_)
  rintro t2 σ3 ⟨⟨ht2, th3, fr3⟩, bnd3⟩
  have k3 : ∀ y, 200 ≤ y → σ3 y = σ1 y := fun y hy => by
    rw [fr3 y (by omega) (by omega), k2 y hy]
  have dr3 : DReg n m k a B σ3 := dr2.frame (fun y a1 a2 => fr3 y (by omega) (by omega))
  refine r_seq (r_mono (r_bounded bnd3 (sizeS_spec (C := C) (V := V) (L := L) dr3
    (by rw [k3 B B200]; exact rL) B200 ez1 ez2 ez3 ez4 ez5 (by omega))) ?_)
  rintro t3 σ4 ⟨⟨ht3, ds4, fr4⟩, bnd4⟩
  have k4 : ∀ y, 200 ≤ y → σ4 y = σ1 y := fun y hy => by
    rw [fr4 y (by omega) (Or.inr (by omega)), k3 y hy]
  have dr4 : DReg n m k a B σ4 := dr3.frame (fun y a1 a2 => fr4 y (by omega) (Or.inl (by omega)))
  have th4 : σ4 125 = (thetaOf n a : ℤ) := by
    rw [fr4 125 (by omega) (Or.inl (by omega))]; exact th3
  have thn : thetaOf n a ≤ n := Nat.min_le_right _ _
  -- first subroutine
  have fl : (pairs fs).length = 2 * a := pf
  refine r_seq (r_mono (r_bounded bnd4 (call1_spec (C := C) (V := V) (θ := thetaOf n a)
    (fsp := pairs fs) dr4 ds4 th4 (fun i hi => by
      rw [k4 _ (by omega)]; exact rfs i hi) fl s3 (fun y hy => by
      rw [k4 y (by omega)]; exact rzero y (by omega)) B200 (by omega) (by omega))) ?_)
  rintro t4 σ5 ⟨⟨ht4, fr5, out1, ⟨ms, hPm, eout⟩, o1⟩, bnd5⟩
  obtain ⟨o10, o1s, o1l, o1v⟩ := o1 (molsL ms) eout (by simp [molsL])
  have V1V : V1 ≤ V := by omega
  have V2V : V2 ≤ V := by omega
  have k5 : ∀ y, 200 ≤ y → y < b1 → σ5 y = σ1 y := fun y h1 h2 => by
    rw [fr5 y (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl h2), k4 y h1]
  have dr5 : DReg n m k a B σ5 := dr4.frame (fun y a1 a2 =>
    fr5 y (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  have ds5 : DSize V1 V2 b1 b2 H σ5 := ds4.frame (fun y a1 a2 =>
    fr5 y (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  have up5 : ∀ y, b2 ≤ y → σ5 y = 0 := fun y hy => by
    rw [fr5 y (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)), k4 y (by omega)]
    exact rzero y (by omega)
  have sub6 := s6 ms hPm
  have len6' := sub6.lenle
  rw [List.length_append] at len6'
  -- second subroutine
  refine r_seq (r_mono (r_bounded bnd5 (call2_spec (C := C) (V := V) (I := I) (ml := molsL ms)
    (V1 := V1) dr5 ds5 (by rw [k5 B B200 (by omega), rL, Il]) (fun i hi => by
      rw [k5 _ (by omega) (by omega)]; exact rI i hi) o10 o1s sub6 up5 B200 (by omega) (by omega)
    o1l (fun x hx => le_trans (Iv x hx) (by omega)) (fun x hx => le_trans (o1v x hx) V1V)
    (by omega))) ?_)
  rintro t5 σ6 ⟨⟨ht5, fr6, out2, ⟨rg, hQr, eout2⟩, o2⟩, bnd6⟩
  obtain ⟨o20, o2s, o2l, o2v⟩ := o2 (famEnc rg) eout2 (by simp [famEnc])
  have wf := hwf ms rg hPm hQr
  have k6 : ∀ y, 200 ≤ y → y < b2 → σ6 y = σ5 y := fun y h1 h2 =>
    fr6 y (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl h2)
  have dr6 : DReg n m k a B σ6 := dr5.frame (fun y a1 a2 =>
    fr6 y (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  have ds6 : DSize V1 V2 b1 b2 H σ6 := ds5.frame (fun y a1 a2 =>
    fr6 y (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  have up6 : ∀ y, H ≤ y → σ6 y = 0 := fun y hy => by
    rw [fr6 y (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
    exact up5 y (by omega)
  -- registers of the chain program
  refine r_seq (r_mono (r_bounded bnd6 (regsS_spec (V := V) dr6 ds6 (by omega))) ?_)
  rintro t6 σ7 ⟨⟨ht6, regs, fr7⟩, bnd7⟩
  have k7 : ∀ y, 200 ≤ y → σ7 y = σ6 y := fun y hy => fr7 y (Or.inr (by omega)) (Or.inr (by omega))
  set D : Data := ⟨n, k, es, fs, ms, rg⟩ with hD
  have Dm : D.es.length = m := hm.symm
  have Da : D.fs.length = a := ha.symm
  have mlen : (molsL ms).length = 1 + 3 * ms.length := by
    simp [molsL, triples_length]; omega
  have flen : (famEnc rg).length ≤ 1 + 2 * n := by
    rw [famEnc_length]
    have h1 : rg.length ≤ n := wf.rgq
    have h2 : (rg.map List.length).sum ≤ n := wf.rgs
    omega
  have msl : ms.length ≤ n := wf.mslen
  set O := H + 18 * n + 200 * (n + m) + 200 with hO
  have cin : CIn D H V O (B + 3) (B + 3 + 2 * m + 2) (b1 + 1) (b2 + 1) σ7 := by
    refine
      { c := ?_, r17 := regs.r17, r18 := regs.r18, r19 := ?_, r34 := regs.r34, r35 := regs.r35,
        r36 := regs.r36, r37 := regs.r37, es := ?_, fs := ?_, ms := ?_, rg := ?_, bE := ?_,
        bF := ?_, bM := ?_, bR := ?_, zero := ?_, hO := ?_, hV := ?_, hV2 := ?_ }
    · rw [Dm]; exact regs.c
    · rw [Da]; exact regs.r19
    · intro i hi
      have hi' : i < (pairs es).length := hi
      rw [k7 _ (by omega), k6 _ (by omega) (by omega), k5 _ (by omega) (by omega)]
      exact res i hi'
    · intro i hi
      have hi' : i < (pairs fs).length := hi
      rw [k7 _ (by omega), k6 _ (by omega) (by omega), k5 _ (by omega) (by omega)]
      exact rfs i hi'
    · intro i hi
      have hi' : i < (molsL ms).length := hi
      rw [k7 _ (by omega), k6 _ (by omega) (by omega)]
      exact o1s i hi'
    · intro i hi
      have hi' : i < (famEnc rg).length := hi
      rw [k7 _ (by omega)]
      exact o2s i hi'
    · rw [Dm]; exact ⟨by omega, by omega⟩
    · rw [Da]; exact ⟨by omega, by omega⟩
    · show 100 ≤ b1 + 1 ∧ b1 + 1 + 3 * ms.length + 1 ≤ H
      exact ⟨by omega, by omega⟩
    · show 100 ≤ b2 + 1 ∧ b2 + 1 + (famEnc rg).length ≤ H
      exact ⟨by omega, by omega⟩
    · intro y h1 h2
      rw [k7 y (by omega)]
      exact up6 y h1
    · show H + 18 * n ≤ O
      omega
    · show H + O + 100 * n + 20 * D.es.length + 20 * D.fs.length + k + 100 ≤ V
      rw [Dm, Da]; omega
    · show 8 * n * n + 40 * n ≤ V
      omega
  refine r_seq (r_mono (r_bounded bnd7 (MinDegST.Chains.chains_spec wf cin (by omega))) ?_)
  rintro t7 σ8 ⟨⟨ht7, ⟨reg, pc, ent, po, T, ord, cout, cseg, c61, clen⟩, fr8⟩, bnd8⟩
  rw [Dm] at ht7
  change t7 ≤ 3000 * (n + m) + 1000 at ht7
  change (chainsOut D reg ent T ord).length ≤ 36 * n + 1 at clen
  have k8 : ∀ y, 200 ≤ y → y < H → σ8 y = σ6 y := fun y h1 h2 => by
    rw [fr8 y (Or.inr (Or.inr ⟨by omega, h2⟩)), k7 y h1]
  have low8 : ∀ y, 100 ≤ y → y < 200 → σ8 y = σ7 y := fun y h1 h2 =>
    fr8 y (Or.inr (Or.inr ⟨h1, by omega⟩))
  have reg8 : ∀ y, 116 ≤ y → y ≤ 130 → σ8 y = σ6 y := fun y h1 h2 => by
    rw [low8 y (by omega) (by omega), fr7 y (Or.inr (by omega)) (Or.inl (by omega))]
  -- all values written at the end are small
  have chv : ∀ x ∈ chainsOut D reg ent T ord, x ≤ V := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := bnd8 (O + i)
    rw [cseg i hi] at this
    simpa using this
  -- output
  refine r_mono (assemble_spec (V := V) (b1 := b1) (b2 := b2) (O := O) (Oo := H + 18 * n +
      100 * (n + m) + 100) (l1 := molsL ms) (l2 := famEnc rg)
    (l3 := chainsOut D reg ent T ord) bnd8
    (by rw [reg8 116 (by omega) (by omega)]; exact dr6.r116)
    (by rw [reg8 126 (by omega) (by omega)]; exact ds6.r126)
    (by rw [reg8 128 (by omega) (by omega)]; exact ds6.r128)
    (by rw [low8 131 (by omega) (by omega)]; exact regs.r131)
    (by rw [fr8 37 (by omega)]; exact regs.r37) c61
    (by rw [k8 b1 (by omega) (by omega), k6 b1 (by omega) (by omega)]; exact o10)
    (fun i hi => by
      rw [k8 _ (by omega) (by omega), k6 _ (by omega) (by omega)]; exact o1s i hi)
    (by rw [k8 b2 (by omega) (by omega)]; exact o20)
    (fun i hi => by rw [k8 _ (by omega) (by omega)]; exact o2s i hi)
    cseg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun x hx => le_trans (o1v x hx) V1V) (fun x hx => le_trans (o2v x hx) V2V) chv) ?_
  rintro t8 σ9 ⟨ht8, hout⟩
  refine ⟨?_, ms, rg, reg, pc, ent, po, T, ord, hPm, hQr, cout, _, rfl, ?_, hout.2⟩
  swap
  · rw [hout.1, hD]; simp [Nat.add_assoc]
  have e3 : (molsL ms).length + (famEnc rg).length + (chainsOut D reg ent T ord).length ≤
      41 * n + 3 := by omega
  omega


end MinDegST.L161
end

theorem solution : type_of% @MinDegST.Chains.chk_main_spec := @MinDegST.Chains.chk_main_spec
