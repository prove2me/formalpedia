-- Prove2me | solution 1 for MinDegST.Driver.binary_search_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T01:04:57.185987+00:00
-- url     : https://prove2.me/submissions/ca7c7499-cc5c-43fb-9715-94767e7487fd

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
import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram
import Theorems.hex_f3.hex_dd.Thm_MinDegST_Driver_trial_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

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

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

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

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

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
/-! Pure facts: connectivity of edge lists, the union-find state, degrees. -/

set_option autoImplicit false

namespace MinDegST.Driver

open Function

/-! ## Union-find -/

end MinDegST.Driver
end

section
/-! Small lemmas shared by the phase proofs. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma lay (q : Par) : q.B + 2 * q.m + 102 = q.HA ∧ q.HA + q.n * q.n = q.PA ∧ q.PA + q.n = q.SZ ∧
    q.SZ + q.n = q.DG ∧ q.DG + q.n = q.FC ∧ q.FC + 2 * q.n = q.BS ∧ q.BS + 2 * q.n + 8 = q.BL := by
  unfold Par.BL Par.BS Par.FC Par.DG Par.SZ Par.PA Par.HA
  omega

lemma static_congr {q : Par} {σ σ' : Regs} (h : Static q σ) (e : ∀ a, IsStatic q a → σ' a = σ a) :
    Static q σ' := by
  have L := lay q
  have r : ∀ a, 2 ≤ a → a < 20 → σ' a = σ a := fun a h1 h2 => e a (Or.inl ⟨h1, h2⟩)
  have mat : ∀ u < q.n, ∀ v < q.n, σ' (q.HA + (u * q.n + v)) = σ (q.HA + (u * q.n + v)) := by
    intro u hu v hv
    have : u * q.n + v < q.n * q.n := by
      calc u * q.n + v < u * q.n + q.n := by omega
        _ = (u + 1) * q.n := by ring
        _ ≤ q.n * q.n := Nat.mul_le_mul_right _ hu
    exact e _ (Or.inr ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 17
    · rw [r _ (by omega) (by omega)]
      first
        | exact h.r2 | exact h.r3 | exact h.r4 | exact h.r5 | exact h.r7 | exact h.r8
        | exact h.r9 | exact h.r10 | exact h.r11 | exact h.r12 | exact h.r13 | exact h.r14
        | exact h.r15 | exact h.r16 | exact h.r17 | exact h.r18 | exact h.r19
  · intro j hj
    have hm : q.E.length = q.m := rfl
    rw [e _ (Or.inr ⟨by omega, by omega⟩)]
    exact h.edges j hj
  · intro u hu v hv ha
    rw [mat u hu v hv]; exact h.mat1 u hu v hv ha
  · intro u hu v hv ha
    rw [mat u hu v hv]; exact h.mat0 u hu v hv ha

lemma copy_spec {Vo s d c S D N : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}
    (hs : σ s = S) (hd : σ d = D) (hc : σ c = N) (h3 : σ 3 = ((1 : ℕ) : ℤ))
    (hs' : s < 128 ∧ s ≠ 30 ∧ s ≠ 31 ∧ s ≠ 32) (hd' : d < 128 ∧ d ≠ 30 ∧ d ≠ 31 ∧ d ≠ 32)
    (hc' : c < 128 ∧ c ≠ 30 ∧ c ≠ 31 ∧ c ≠ 32)
    (hS : 128 ≤ S) (hD : 128 ≤ D) (hdis : S + N ≤ D ∨ D + N ≤ S)
    (hSV : S + N ≤ Vo) (hDV : D + N ≤ Vo) (h1 : 1 ≤ Vo)
    (hQ : ∀ k σ', k ≤ 7 * N + 3 → (∀ i < N, σ' (D + i) = σ (S + i)) →
      (∀ a, a ≠ 30 → a ≠ 31 → a ≠ 32 → (a < D ∨ D + N ≤ a) → σ' a = σ a) → Q k σ') :
    Runs Vo (copyBlk s d c) σ Q := by
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_count (N := N) (c := 5)
    (fun i τ => (∀ j < i, τ (D + j) = σ (S + j)) ∧
      ∀ a, a ≠ 30 → a ≠ 31 → a ≠ 32 → (a < D ∨ D + i ≤ a) → τ a = σ a) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun j hj => by omega, fun a ha _ _ _ => update_of_ne ha _ _⟩
  · simp
  · rw [update_of_ne (by omega)]; exact hc
  · rintro i hi τ ⟨hI, hfr⟩ h30 hcτ
    have es : τ s = (S : ℤ) := by
      rw [hfr s hs'.2.1 hs'.2.2.1 hs'.2.2.2 (Or.inl (by omega))]; exact hs
    have ed : τ d = (D : ℤ) := by
      rw [hfr d hd'.2.1 hd'.2.2.1 hd'.2.2.2 (Or.inl (by omega))]; exact hd
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := by
      rw [hfr 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact h3
    refine r_seq (r_addN S i es h30 (by omega) ?_)
    refine r_seq (r_loadN (S + i) (σ (S + i)) (by simp) ?_ ?_)
    · rw [update_of_ne (by omega)]
      exact hfr _ (by omega) (by omega) (by omega) (by omega)
    refine r_seq (r_addN D i ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact ed
    · simp (disch := omega) only [update_of_ne]; exact h30
    refine r_seq (r_storeN (D + i) (σ (S + i)) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne, update_self]
    refine r_addN i 1 ?_ ?_ (by omega) ?_
    · simp (disch := omega) only [update_of_ne]; exact h30
    · simp (disch := omega) only [update_of_ne]; exact e3
    refine ⟨by omega, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      rw [update_of_ne (by omega)]
      by_cases e : j = i
      · subst e; rw [update_self]
      · simp (disch := omega) only [update_of_ne]
        exact hI j (by omega)
    · intro a h30' h31 h32 ha
      simp (disch := omega) only [update_of_ne]
      exact hfr a h30' h31 h32 (by omega)
    · simp
    · simp (disch := omega) only [update_of_ne]; exact hcτ
  · rintro k τ hk ⟨hI, hfr⟩ _ _
    exact hQ _ _ (by omega) hI hfr

lemma emem_congr {σ σ' : Regs} {a : ℕ} {F : List (ℕ × ℕ)} (h : EMem σ a F)
    (e : ∀ j < 2 * F.length, σ' (a + j) = σ (a + j)) : EMem σ' a F :=
  fun j hj => (e j hj).trans (h j hj)

lemma size_half {d : ℕ} (hd : 0 < d) : Nat.size (d / 2) + 1 = Nat.size d := by
  have := Nat.size_bit (b := d.bodd) (n := d.div2) (by rw [Nat.bit_bodd_div2]; omega)
  rw [Nat.bit_bodd_div2, Nat.div2_val] at this
  omega

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

end MinDegST.Driver
end

section
set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma copyBest_spec {Vo : ℕ} {q : Par} {σ : Regs} {F : List (ℕ × ℕ)} {Q : ℕ → Regs → Prop}
    (hq : Static q σ) (hB : 128 ≤ q.B) (hVo : q.BL + 4 ≤ Vo) (hF : F.length + 1 ≤ q.n)
    (h21 : σ 21 = F.length) (hm : EMem σ q.FC F)
    (hQ : ∀ t σ', t ≤ 14 * q.n + 8 → EMem σ' (q.BS + 1) F →
      (∀ a, (a < 30 ∨ 35 ≤ a) → (a < q.BS ∨ q.BL ≤ a) → σ' a = σ a) → Q t σ') :
    Runs Vo copyBest σ Q := by
  have L := lay q
  have h3 := hq.r3
  refine r_seq (r_addN F.length F.length h21 h21 (by omega) ?_)
  refine r_seq (r_addN q.BS 1 ?_ ?_ (by omega) ?_)
  · rw [update_of_ne (by omega)]; exact hq.r12
  · rw [update_of_ne (by omega)]; exact h3
  refine copy_spec (S := q.FC) (D := q.BS + 1) (N := F.length + F.length) ?_ (update_self _ _ _)
    ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun t σ' ht c f => ?_)
  · simp (disch := omega) only [update_of_ne]; exact hq.r11
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne]; exact h3
  refine hQ _ _ (by omega) (fun j hj => ?_) (fun a h1 h2 => ?_)
  · rw [c j (by omega)]
    simp (disch := omega) only [update_of_ne]
    exact hm j hj
  · rw [f a (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]

structure SInv (q : Par) (Has : ℕ → Prop) (σ : Regs) (lo hi : ℕ) : Prop where
  h25 : σ 25 = lo
  h26 : σ 26 = hi
  le : lo ≤ hi
  lt : hi < q.n
  low : ∀ h < lo, ¬ Has h
  best : ∃ F, Good q.n q.E hi F ∧ F.length + 1 = q.n ∧ EMem σ (q.BS + 1) F
  budget : ∃ J, J ≤ (1 + Nat.size q.n - Nat.size (hi - lo)) * q.J1 ∧
    σ 23 = ((q.BL + J * (q.V + 1) : ℕ) : ℤ) ∧ ∀ a, q.BL + J * (q.V + 1) ≤ a → σ a = 0
  size : Nat.size (hi - lo) ≤ Nat.size q.n

lemma static_keep {q : Par} {σ σ' : Regs} (h : Static q σ) (k : ∀ a, KeepT q a → σ' a = σ a) :
    Static q σ' :=
  static_congr h (fun a ha => k a (by unfold IsStatic at ha; unfold KeepT; omega))

lemma budget_le {q : Par} {s x J : ℕ} (hs : s ≤ q.n) (hJ : J ≤ (1 + s - x) * q.J1) :
    J + q.J1 ≤ q.Jmax := by
  have h1 : (1 + s - x) * q.J1 + q.J1 = (1 + s - x + 1) * q.J1 := by ring
  have h2 : (1 + s - x + 1) * q.J1 ≤ (q.n + 3) * q.J1 := Nat.mul_le_mul_right _ (by omega)
  unfold Par.Jmax
  omega

set_option maxHeartbeats 2000000 in
lemma search_step {Vo lo hi : ℕ} {q : Par} {Has : ℕ → Prop} {σ : Regs} (H : Hyp q Vo Has)
    (mono : ∀ a b, Has a → a ≤ b → Has b) (hq : Static q σ) (I : SInv q Has σ lo hi)
    (hlt : lo < hi) :
    Runs Vo (searchBody q.P1 q.P2) σ (fun t σ' => t ≤ q.Ctrial + 20 * q.n + 30 ∧
      ∃ lo' hi', Static q σ' ∧ SInv q Has σ' lo' hi' ∧ Nat.size (hi' - lo') < Nat.size (hi - lo)) := by
  have L := lay q
  have hB := H.Bge
  have hbig := H.bigC
  have hbig' := H.big
  have hn2 := H.n2
  have hBLVo : q.BL + 4 ≤ Vo := by
    have : q.BL + 2 * (q.V + 1) ≤ q.BL + (q.Jmax + 2) * (q.V + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have := H.Vin
    omega
  have h3 := hq.r3
  have hnn : 2 * q.n ≤ Vo := by
    have := H.Vin
    have : q.V ≤ q.V * q.V + q.V := Nat.le_add_left _ _
    omega
  have hhi := I.lt
  refine r_seq (r_addN lo hi I.h25 I.h26 (by omega) ?_)
  refine r_seq (r_constN 2 (by omega) ?_)
  obtain ⟨mid, hmid⟩ : ∃ mid, mid = (lo + hi) / 2 := ⟨_, rfl⟩
  have ediv : update (update σ 27 ((lo + hi : ℕ) : ℤ)) 33 ((2 : ℕ) : ℤ) 27 /
      update (update σ 27 ((lo + hi : ℕ) : ℤ)) 33 ((2 : ℕ) : ℤ) 33 = (mid : ℤ) := by
    simp (disch := omega) only [update_of_ne, update_self]
    rw [hmid]; norm_cast
  refine r_seq (r_div (by rw [ediv, Int.natAbs_natCast]; omega) ?_)
  rw [ediv]
  refine r_seq (r_copy ?_)
  rw [update_self]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update σ 27 ((lo + hi : ℕ) : ℤ)) 33
      ((2 : ℕ) : ℤ)) 27 (mid : ℤ)) 20 (mid : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 20 → a ≠ 27 → a ≠ 33 → τ a = σ a := by
    intro a h1 h2 h4
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t20 : τ 20 = mid := by rw [hτ, update_self]
  have t27 : τ 27 = mid := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have hqτ : Static q τ := static_congr hq (fun a ha => g a (by unfold IsStatic at ha; omega)
    (by unfold IsStatic at ha; omega) (by unfold IsStatic at ha; omega))
  have hmidlo : lo ≤ mid := by omega
  have hmidhi : mid < hi := by omega
  obtain ⟨J, hJ, h23, hz⟩ := I.budget
  have hJ' : J + q.J1 ≤ q.Jmax := budget_le (size_le_self _) hJ
  refine r_seq (trial_spec (k := mid) (J0 := J) H hqτ (by omega) t20 hJ'
    ((g 23 (by omega) (by omega) (by omega)).trans h23)
    (fun a ha => (g a (by omega) (by omega) (by omega)).trans (hz a ha))
    (fun t1 σ1 ht1 keep ⟨J', hJ'', h23', hz'⟩ hres => ?_))
  have hq1 : Static q σ1 := static_keep hqτ keep
  have z25 : σ1 25 = lo := (keep 25 (by unfold KeepT; omega)).trans
    ((g 25 (by omega) (by omega) (by omega)).trans I.h25)
  have z26 : σ1 26 = hi := (keep 26 (by unfold KeepT; omega)).trans
    ((g 26 (by omega) (by omega) (by omega)).trans I.h26)
  have z27 : σ1 27 = mid := (keep 27 (by unfold KeepT; omega)).trans t27
  obtain ⟨F0, hG0, hl0, hm0⟩ := I.best
  have z_best : EMem σ1 (q.BS + 1) F0 := emem_congr hm0 (fun x hx => by
    rw [keep _ (by unfold KeepT; omega), g _ (by omega) (by omega) (by omega)])
  have z5 : σ1 5 = ((0 : ℕ) : ℤ) := hq1.r5
  -- the budget after the trial
  have budget : ∀ d, Nat.size d + 1 ≤ Nat.size (hi - lo) →
      J' ≤ (1 + Nat.size q.n - Nat.size d) * q.J1 := by
    intro d hd
    have hs := I.size
    have e : (1 + Nat.size q.n - Nat.size (hi - lo)) * q.J1 + q.J1
        = (1 + Nat.size q.n - Nat.size (hi - lo) + 1) * q.J1 := by ring
    have : (1 + Nat.size q.n - Nat.size (hi - lo) + 1) * q.J1
        ≤ (1 + Nat.size q.n - Nat.size d) * q.J1 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hhalf := size_half (d := hi - lo) (by omega)
  rcases hres with ⟨h1, F, hG, hlen, he, hm⟩ | ⟨h1, hno⟩
  · refine r_ifle (fun c => absurd c (by rw [h1, z5]; simp)) (fun _ => ?_)
    refine r_seq (copyBest_spec (F := F) hq1 (by omega) hBLVo (by omega) he hm
      (fun t2 σ2 ht2 hb fr => ?_))
    refine r_copy ?_
    rw [fr 27 (by omega) (by omega), z27]
    obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = update σ2 26 (mid : ℤ) := ⟨_, rfl⟩
    rw [← hσ3]
    have g3 : ∀ a, a ≠ 26 → σ3 a = σ2 a := fun a h => by rw [hσ3, update_of_ne h]
    have c1 : Nat.size (mid - lo) + 1 ≤ Nat.size (hi - lo) := by
      rw [← hhalf, show mid - lo = (hi - lo) / 2 by omega]
    have hq3 : Static q σ3 := static_congr hq1 (fun a ha => by
      unfold IsStatic at ha
      rw [g3 a (by omega), fr a (by omega) (by omega)])
    refine ⟨by omega, lo, mid, hq3, ?_, by omega⟩
    refine ⟨?_, by rw [hσ3, update_self], hmidlo, by omega, I.low,
      ⟨F, hG, hlen, emem_congr hb (fun x hx => g3 _ (by omega))⟩,
      ⟨J', budget _ c1, ?_, fun a ha => ?_⟩, by have := I.size; omega⟩
    · rw [g3 25 (by omega), fr 25 (by omega) (by omega)]; exact z25
    · rw [g3 23 (by omega), fr 23 (by omega) (by omega)]; exact h23'
    · have : q.BL ≤ a := le_trans (Nat.le_add_right _ _) ha
      rw [g3 a (by omega), fr a (by omega) (by omega)]
      exact hz' a ha
  · refine r_ifle (fun _ => ?_) (fun c => absurd (by rw [h1, z5]; simp) c)
    refine r_addN mid 1 z27 hq1.r3 (by omega) ?_
    obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = update σ1 25 ((mid + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hσ3]
    have g3 : ∀ a, a ≠ 25 → σ3 a = σ1 a := fun a h => by rw [hσ3, update_of_ne h]
    have c1 : Nat.size (hi - (mid + 1)) + 1 ≤ Nat.size (hi - lo) := by
      have : Nat.size (hi - (mid + 1)) ≤ Nat.size ((hi - lo) / 2) := Nat.size_le_size (by omega)
      omega
    have hq3 : Static q σ3 := static_congr hq1 (fun a ha => by
      unfold IsStatic at ha
      exact g3 a (by omega))
    refine ⟨by omega, mid + 1, hi, hq3, ?_, by omega⟩
    refine ⟨by rw [hσ3, update_self], (g3 26 (by omega)).trans z26, by omega, hhi,
      fun h hh hH => hno (mono h mid hH (by omega)),
      ⟨F0, hG0, hl0, emem_congr z_best (fun x hx => g3 _ (by omega))⟩,
      ⟨J', budget _ c1, (g3 23 (by omega)).trans h23', fun a ha => ?_⟩, by have := I.size; omega⟩
    have : q.BL ≤ a := le_trans (Nat.le_add_right _ _) ha
    rw [g3 a (by omega)]
    exact hz' a ha

theorem chk_binary_search_spec {Vo : ℕ} {q : Par} {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp q Vo Has) (mono : ∀ a b, Has a → a ≤ b → Has b) (top : Has (q.n - 1))
    (hq : Static q σ) (h23 : σ 23 = (q.BL : ℤ)) (hz : ∀ a, q.BL ≤ a → σ a = 0)
    (hQ : ∀ t σ' F, t ≤ Csearch q → Found q Has F → σ' 1 = (q.BS : ℤ) →
      σ' q.BS = ((2 * (q.n - 1) : ℕ) : ℤ) → EMem σ' (q.BS + 1) F → Q t σ') :
    Runs Vo (search q.P1 q.P2) σ Q := by
  have L := lay q
  have hB := H.Bge
  have hbig := H.bigC
  have hbig' := H.big
  have hn2 := H.n2
  have hBLVo : q.BL + 4 ≤ Vo := by
    have : q.BL + 2 * (q.V + 1) ≤ q.BL + (q.Jmax + 2) * (q.V + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have := H.Vin
    omega
  have h3 := hq.r3
  have hnn : 2 * q.n ≤ Vo := by
    have := H.Vin
    have : q.V ≤ q.V * q.V + q.V := Nat.le_add_left _ _
    omega
  refine r_seq (r_subN q.n 1 hq.r2 h3 (by omega) (by omega) ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update σ 20 ((q.n - 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 20 → τ a = σ a := fun a h => by rw [hτ, update_of_ne h]
  have hqτ : Static q τ := static_congr hq (fun a ha => g a (by unfold IsStatic at ha; omega))
  have hJ1 : q.J1 ≤ q.Jmax := Nat.le_mul_of_pos_left _ (by omega)
  refine r_seq (trial_spec (k := q.n - 1) (J0 := 0) H hqτ (by omega) (by rw [hτ, update_self])
    (by omega) (by rw [g 23 (by omega)]; simpa using h23)
    (fun a ha => (g a (by omega)).trans (hz a (by simpa using ha)))
    (fun t1 σ1 ht1 keep ⟨J, hJ, h23', hz'⟩ hres => ?_))
  have hq1 : Static q σ1 := static_keep hqτ keep
  obtain ⟨F, hG, hlen, he, hm⟩ : ∃ F, Good q.n q.E (q.n - 1) F ∧ F.length + 1 = q.n ∧
      σ1 21 = (F.length : ℤ) ∧ EMem σ1 q.FC F := by
    rcases hres with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd top h
  refine r_seq (copyBest_spec (F := F) hq1 (by omega) hBLVo (by omega) he hm
    (fun t2 σ2 ht2 hb fr => ?_))
  have hq2 : Static q σ2 := static_congr hq1 (fun a ha => by
    unfold IsStatic at ha; exact fr a (by omega) (by omega))
  refine r_seq (r_constN 0 (Nat.zero_le _) ?_)
  refine r_seq (r_subN q.n 1 ?_ ?_ (by omega) (by omega) ?_)
  · rw [update_of_ne (by omega)]; exact hq2.r2
  · rw [update_of_ne (by omega)]; exact hq2.r3
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = update (update σ2 25 ((0 : ℕ) : ℤ)) 26 ((q.n - 1 : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  rw [← hσ3]
  have g3 : ∀ a, a ≠ 25 → a ≠ 26 → σ3 a = σ2 a := by
    intro a h1 h2
    rw [hσ3]; simp (disch := omega) only [update_of_ne]
  have hq3 : Static q σ3 := static_congr hq2 (fun a ha => by
    unfold IsStatic at ha; exact g3 a (by omega) (by omega))
  have hsz : Nat.size (q.n - 1 - 0) ≤ Nat.size q.n := Nat.size_le_size (by omega)
  have I0 : SInv q Has σ3 0 (q.n - 1) := by
    refine ⟨?_, by rw [hσ3, update_self], Nat.zero_le _, by omega, fun h hh => by omega,
      ⟨F, hG, hlen, emem_congr hb (fun x hx => g3 _ (by omega) (by omega))⟩,
      ⟨J, ?_, ?_, fun a ha => ?_⟩, hsz⟩
    · rw [hσ3]; simp (disch := omega) only [update_of_ne, update_self]
    · have : 1 * q.J1 ≤ (1 + Nat.size q.n - Nat.size (q.n - 1 - 0)) * q.J1 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [g3 23 (by omega) (by omega), fr 23 (by omega) (by omega)]; exact h23'
    · have : q.BL ≤ a := le_trans (Nat.le_add_right _ _) ha
      rw [g3 a (by omega) (by omega), fr a (by omega) (by omega)]
      exact hz' a ha
  obtain ⟨C, hC⟩ : ∃ C, C = q.Ctrial + 20 * q.n + 40 := ⟨_, rfl⟩
  refine r_seq (r_whileP (fun p σ' => ∃ lo hi, Static q σ' ∧ SInv q Has σ' lo hi ∧
    Nat.size (hi - lo) * C ≤ p) (Nat.size q.n * C) ?_ ?_ ?_)
  · exact ⟨0, q.n - 1, hq3, I0, Nat.mul_le_mul_right _ hsz⟩
  · rintro p σ' ⟨lo, hi, hq', I, hp⟩ hc
    have hlt : lo < hi := by rw [I.h25, I.h26] at hc; exact_mod_cast hc
    refine r_mono (search_step H mono hq' I hlt) (fun t σ'' h => ?_)
    obtain ⟨ht, lo', hi', hq'', I', hd⟩ := h
    refine ⟨Nat.size (hi' - lo') * C, ⟨lo', hi', hq'', I', le_rfl⟩, ?_⟩
    have : (Nat.size (hi' - lo') + 1) * C ≤ Nat.size (hi - lo) * C := Nat.mul_le_mul_right _ hd
    rw [add_mul, one_mul] at this
    omega
  · rintro t p σ' ⟨lo, hi, hq', I, hp⟩ hnc ht
    have hge : hi ≤ lo := by
      rw [I.h25, I.h26] at hnc
      have : ¬ lo < hi := fun h => hnc (by exact_mod_cast h)
      omega
    have hlh : lo = hi := le_antisymm I.le hge
    obtain ⟨F, hG, hlen, hm⟩ := I.best
    have found : Found q Has F :=
      ⟨hi, hG, hlen, fun h hh => not_lt.mp fun c => I.low h (by omega) hh⟩
    refine r_seq (r_subN q.n 1 hq'.r2 hq'.r3 (by omega) (by omega) ?_)
    refine r_seq (r_addN (q.n - 1) (q.n - 1) (update_self _ _ _) (update_self _ _ _) (by omega) ?_)
    simp only [update_idem]
    refine r_seq (r_storeN q.BS ((q.n - 1 + (q.n - 1) : ℕ) : ℤ) ?_ (update_self _ _ _) ?_)
    · rw [update_of_ne (by omega)]; exact hq'.r12
    refine r_copy (hQ _ _ F ?_ found ?_ ?_ ?_)
    · have e : (Nat.size q.n + 2) * C = Nat.size q.n * C + 2 * C := by ring
      unfold Csearch
      rw [← hC]
      omega
    · rw [update_self, update_of_ne (by omega), update_of_ne (by omega)]; exact hq'.r12
    · rw [update_of_ne (by omega), update_self]; congr 1; omega
    · refine emem_congr hm (fun x hx => ?_)
      simp (disch := omega) only [update_of_ne]

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_binary_search_spec := @MinDegST.Driver.chk_binary_search_spec
