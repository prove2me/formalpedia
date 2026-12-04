-- Prove2me | solution 1 for MinDegST.Driver.setup_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:50:01.888052+00:00
-- url     : https://prove2.me/submissions/a70f8bcf-4927-4032-ab9e-a1bd22d334ed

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
import Theorems.hex_5a.hex_3d.Thm_MinDegST_Driver_bounds_spec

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

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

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

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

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

lemma pairs_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) : pairs (e :: l) = e.1 :: e.2 :: pairs l := rfl

lemma pairs_getD (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length) :
    (pairs l).getD (2 * i) 0 = l[i].1 ∧ (pairs l).getD (2 * i + 1) 0 = l[i].2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons e l ih =>
    cases i with
    | zero => simp [pairs_cons]
    | succ i =>
      have := ih i (by simpa using hi)
      rw [pairs_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      simpa only [List.getD_cons_succ, List.getElem_cons_succ] using this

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

lemma emem_get {σ : Regs} {a : ℕ} {F : List (ℕ × ℕ)} (h : EMem σ a F) (i : ℕ) (hi : i < F.length) :
    σ (a + 2 * i) = (F[i].1 : ℕ) ∧ σ (a + (2 * i + 1)) = (F[i].2 : ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [h _ (by omega), (pairs_getD F i hi).1]
  · rw [h _ (by omega), (pairs_getD F i hi).2]

lemma emem_congr {σ σ' : Regs} {a : ℕ} {F : List (ℕ × ℕ)} (h : EMem σ a F)
    (e : ∀ j < 2 * F.length, σ' (a + j) = σ (a + j)) : EMem σ' a F :=
  fun j hj => (e j hj).trans (h j hj)

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

end MinDegST.Driver
end

section
set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma idx_inj {n u v u' v' : ℕ} (hv : v < n) (hv' : v' < n) (h : u * n + v = u' * n + v') :
    u = u' ∧ v = v' := by
  have a : (u * n + v) / n = u := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have b : (u' * n + v') / n = u' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv', Nat.add_zero]
  have e : u = u' := by rw [← a, h, b]
  subst e
  exact ⟨rfl, by omega⟩

lemma idx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) : u * n + v < n * n := by
  calc u * n + v < u * n + n := by omega
    _ = (u + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ hu

lemma matrix_spec {Vo n HA B : ℕ} {E : List (ℕ × ℕ)} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h2 : σ 2 = n) (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h4 : σ 4 = E.length) (h7 : σ 7 = HA)
    (h18 : σ 18 = (B + 3 : ℕ)) (hE : EMem σ (B + 3) E) (hEn : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hB : 128 ≤ B) (hHA : B + 3 + 2 * E.length ≤ HA)
    (hVo : HA + n * n + 2 * E.length + 4 ≤ Vo) (h0 : ∀ a < n * n, σ (HA + a) = 0)
    (hQ : ∀ t σ', t ≤ 20 * E.length + 10 →
      (∀ u < n, ∀ v < n, Adj E u v → σ' (HA + (u * n + v)) = 1) →
      (∀ u < n, ∀ v < n, ¬ Adj E u v → σ' (HA + (u * n + v)) = 0) →
      (∀ z, (z < 33 ∨ 38 ≤ z) → (z < HA ∨ HA + n * n ≤ z) → σ' z = σ z) → Q t σ') :
    Runs Vo matrix σ Q := by
  have hnn : 128 ≤ HA := by omega
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_copy ?_)
  have e18 : update σ 33 (0 : ℤ) 18 = ((B + 3 : ℕ) : ℤ) := by
    rw [update_of_ne (by omega)]; exact h18
  rw [e18]
  refine r_count (N := E.length) (c := 14)
    (fun i τ => τ 34 = ((B + 3 + 2 * i : ℕ) : ℤ) ∧
      (∀ u < n, ∀ v < n, Adj (E.take i) u v → τ (HA + (u * n + v)) = 1) ∧
      (∀ u < n, ∀ v < n, ¬ Adj (E.take i) u v → τ (HA + (u * n + v)) = 0) ∧
      ∀ z, (z < 33 ∨ 38 ≤ z) → (z < HA ∨ HA + n * n ≤ z) → τ z = σ z) ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, fun u _ v _ h => by simp [Adj] at h, fun u hu v hv _ => ?_, fun z h1 h2' => ?_⟩
    · simp (disch := omega) only [update_of_ne]
      exact h0 _ (idx_lt hu hv)
    · simp (disch := omega) only [update_of_ne]
  · simp
  · simp (disch := omega) only [update_of_ne]; exact h4
  · rintro i hi τ ⟨h34, m1, m0, hfr⟩ h33 h4'
    have g : ∀ z, z < 33 → τ z = σ z := fun z hz => hfr z (Or.inl hz) (Or.inl (by omega))
    obtain ⟨he1, he2⟩ := hEn _ (List.getElem_mem hi)
    have eg := emem_get hE i hi
    obtain ⟨u, hu⟩ : ∃ u, u = E[i].1 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = E[i].2 := ⟨_, rfl⟩
    rw [← hu, ← hv] at eg
    rw [← hu] at he1
    rw [← hv] at he2
    have cu : τ (B + 3 + 2 * i) = u := by
      rw [hfr _ (Or.inr (by omega)) (Or.inl (by omega))]; exact eg.1
    have cv : τ (B + 3 + 2 * i + 1) = v := by
      rw [hfr _ (Or.inr (by omega)) (Or.inl (by omega)), Nat.add_assoc]; exact eg.2
    have uvn := idx_lt he1 he2
    have vun := idx_lt he2 he1
    have t2 : τ 2 = n := (g 2 (by omega)).trans h2
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := (g 3 (by omega)).trans h3
    have t7 : τ 7 = HA := (g 7 (by omega)).trans h7
    refine r_seq (r_loadN (B + 3 + 2 * i) (u : ℤ) h34 cu ?_)
    refine r_seq (r_addN (B + 3 + 2 * i) 1 ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact h34
    · simp (disch := omega) only [update_of_ne]; exact t3
    refine r_seq (r_loadN (B + 3 + 2 * i + 1) (v : ℤ) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne]; exact cv
    simp only [update_idem]
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update τ 35 (u : ℤ)) 36 (v : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have g1 : ∀ z, z ≠ 35 → z ≠ 36 → τ1 z = τ z := by
      intro z a b
      rw [hτ1, update_of_ne b, update_of_ne a]
    have a35 : τ1 35 = u := by rw [hτ1, update_of_ne (by omega), update_self]
    have a36 : τ1 36 = v := by rw [hτ1, update_self]
    have b2 : τ1 2 = n := (g1 2 (by omega) (by omega)).trans t2
    have b7 : τ1 7 = HA := (g1 7 (by omega) (by omega)).trans t7
    have b3 : τ1 3 = ((1 : ℕ) : ℤ) := (g1 3 (by omega) (by omega)).trans t3
    have mul1 : τ1 35 * τ1 2 = ((u * n : ℕ) : ℤ) := by rw [a35, b2, Nat.cast_mul]
    refine r_seq (r_mul (by rw [mul1, Int.natAbs_natCast]; omega) ?_)
    rw [mul1]
    refine r_seq (r_addN (u * n) v (by simp) ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact a36
    refine r_seq (r_addN HA (u * n + v) ?_ (by simp) (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact b7
    refine r_seq (r_storeN (HA + (u * n + v)) ((1 : ℕ) : ℤ) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne]; exact b3
    simp only [update_idem]
    obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update (update τ1 37 ((HA + (u * n + v) : ℕ) : ℤ))
        (HA + (u * n + v)) ((1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ2]
    have g2 : ∀ z, z ≠ 37 → z ≠ HA + (u * n + v) → τ2 z = τ1 z := by
      intro z a b
      rw [hτ2, update_of_ne b, update_of_ne a]
    have c35 : τ2 35 = u := (g2 35 (by omega) (by omega)).trans a35
    have c36 : τ2 36 = v := (g2 36 (by omega) (by omega)).trans a36
    have c2 : τ2 2 = n := (g2 2 (by omega) (by omega)).trans b2
    have c7 : τ2 7 = HA := (g2 7 (by omega) (by omega)).trans b7
    have c3 : τ2 3 = ((1 : ℕ) : ℤ) := (g2 3 (by omega) (by omega)).trans b3
    have mul2 : τ2 36 * τ2 2 = ((v * n : ℕ) : ℤ) := by rw [c36, c2, Nat.cast_mul]
    refine r_seq (r_mul (by rw [mul2, Int.natAbs_natCast]; omega) ?_)
    rw [mul2]
    refine r_seq (r_addN (v * n) u (by simp) ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact c35
    refine r_seq (r_addN HA (v * n + u) ?_ (by simp) (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact c7
    refine r_seq (r_storeN (HA + (v * n + u)) ((1 : ℕ) : ℤ) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne]; exact c3
    simp only [update_idem]
    obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update τ2 37 ((HA + (v * n + u) : ℕ) : ℤ))
        (HA + (v * n + u)) ((1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ3]
    have g3 : ∀ z, z ≠ 37 → z ≠ HA + (v * n + u) → τ3 z = τ2 z := by
      intro z a b
      rw [hτ3, update_of_ne b, update_of_ne a]
    have d34 : τ3 34 = ((B + 3 + 2 * i : ℕ) : ℤ) := by
      rw [g3 34 (by omega) (by omega), g2 34 (by omega) (by omega),
        g1 34 (by omega) (by omega)]; exact h34
    have d3 : τ3 3 = ((1 : ℕ) : ℤ) := (g3 3 (by omega) (by omega)).trans c3
    have d33 : τ3 33 = (i : ℤ) := by
      rw [g3 33 (by omega) (by omega), g2 33 (by omega) (by omega),
        g1 33 (by omega) (by omega)]; exact h33
    have d4 : τ3 4 = (E.length : ℤ) := by
      rw [g3 4 (by omega) (by omega), g2 4 (by omega) (by omega),
        g1 4 (by omega) (by omega)]; exact h4'
    refine r_seq (r_addN (B + 3 + 2 * i) 1 d34 d3 (by omega) ?_)
    refine r_seq (r_addN (B + 3 + 2 * i + 1) 1 (update_self _ _ _) ?_ (by omega) ?_)
    · rw [update_of_ne (by omega)]; exact d3
    refine r_addN i 1 ?_ ?_ (by omega) ?_
    · simp (disch := omega) only [update_of_ne]; exact d33
    · simp (disch := omega) only [update_of_ne]; exact d3
    simp only [update_idem]
    -- the matrix after this edge
    have adj_succ : ∀ a b, Adj (E.take (i + 1)) a b ↔
        Adj (E.take i) a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b
      have hpair : E[i] = (u, v) := by rw [hu, hv]
      unfold Adj
      rw [List.take_succ_eq_append_getElem hi, hpair]
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      tauto
    have mat : ∀ a < n, ∀ b < n, ∀ w1 w2 : ℤ,
        update (update τ3 34 w1) 33 w2 (HA + (a * n + b))
          = if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else τ (HA + (a * n + b)) := by
      intro a ha b hb w1 w2
      have abn := idx_lt ha hb
      rw [update_of_ne (by omega), update_of_ne (by omega)]
      by_cases e2 : a = v ∧ b = u
      · rw [if_pos (Or.inr e2), hτ3, e2.1, e2.2, update_self]; rfl
      have n2 : HA + (a * n + b) ≠ HA + (v * n + u) := fun h =>
        e2 (idx_inj hb he1 (Nat.add_left_cancel h))
      rw [g3 _ (by omega) n2]
      by_cases e1 : a = u ∧ b = v
      · rw [if_pos (Or.inl e1), hτ2, e1.1, e1.2, update_self]; rfl
      have n1 : HA + (a * n + b) ≠ HA + (u * n + v) := fun h =>
        e1 (idx_inj hb he2 (Nat.add_left_cancel h))
      rw [if_neg (not_or.2 ⟨e1, e2⟩), g2 _ (by omega) n1, g1 _ (by omega) (by omega)]
    refine ⟨by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [update_of_ne (by omega), update_self]; congr 1
    · intro a ha b hb h
      rw [mat a ha b hb]
      split_ifs with c
      · rfl
      · rcases (adj_succ a b).1 h with h | h
        exacts [m1 a ha b hb h, absurd h c]
    · intro a ha b hb h
      rw [mat a ha b hb, if_neg (fun c => h ((adj_succ a b).2 (Or.inr c)))]
      exact m0 a ha b hb (fun h' => h ((adj_succ a b).2 (Or.inl h')))
    · intro z h1 h2'
      have n1 : z ≠ HA + (u * n + v) := by omega
      have n2 : z ≠ HA + (v * n + u) := by omega
      rw [update_of_ne (by omega), update_of_ne (by omega), g3 z (by omega) n2,
        g2 z (by omega) n1, g1 z (by omega) (by omega)]
      exact hfr z h1 h2'
    · simp
    · rw [update_of_ne (by omega), update_of_ne (by omega)]; exact d4
  · rintro t τ ht ⟨_, m1, m0, hfr⟩ _ _
    rw [List.take_length] at m1 m0
    exact hQ _ _ (by omega) m1 m0 hfr

set_option maxHeartbeats 2000000 in
theorem chk_setup_spec {Vo n B W Z C K1 K2 c2 B1 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp (parOf n E B W Z C K1 K2 c2 B1 P1 P2) Vo Has)
    (hW : 1 ≤ W) (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (h1 : σ 1 = B) (h0 : σ 0 = (2 + 2 * E.length : ℕ)) (h2 : σ 2 = n)
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h4 : σ 4 = E.length) (h5 : σ 5 = ((0 : ℕ) : ℤ))
    (h18 : σ 18 = (B + 3 : ℕ)) (h19 : σ 19 = (2 * E.length : ℕ)) (hE : EMem σ (B + 3) E)
    (hz : ∀ a, B + (2 + 2 * E.length) + 32 ≤ a → σ a = 0)
    (hQ : ∀ t σ', t ≤ setupCost n E.length W c2 →
      Static (parOf n E B W Z C K1 K2 c2 B1 P1 P2) σ' →
      σ' 23 = ((parOf n E B W Z C K1 K2 c2 B1 P1 P2).BL : ℤ) →
      (∀ a, (parOf n E B W Z C K1 K2 c2 B1 P1 P2).BL ≤ a → σ' a = 0) → Q t σ') :
    Runs Vo (setup W Z C K1 K2 c2) σ Q := by
  obtain ⟨q, hq⟩ : ∃ q, q = parOf n E B W Z C K1 K2 c2 B1 P1 P2 := ⟨_, rfl⟩
  rw [← hq] at H hQ
  have qn : q.n = n := by rw [hq]; rfl
  have qE : q.E = E := by rw [hq]; rfl
  have qm : q.m = E.length := by rw [Par.m, qE]
  have qB : q.B = B := by rw [hq]; rfl
  have qC : q.C = C := by rw [hq]; rfl
  have qV : q.V = (2 * (n + E.length + 2)) ^ W + Z := by rw [hq]; rfl
  have qT1 : q.T1 = K1 * (E.length * n + 1) := by rw [hq]; rfl
  have qT2 : q.T2 = K2 * (E.length * Nat.size (n + 2) ^ c2 + 1) := by rw [hq]; rfl
  have L := lay q
  rw [qn, qm, qB] at L
  have hn2 := H.n2
  rw [qn] at hn2
  have hBge := H.Bge
  rw [qm, qB] at hBge
  have hEn : ∀ e ∈ E, e.1 < n ∧ e.2 < n := by
    have := H.Elt; rwa [qE, qn] at this
  have hbig := H.bigC
  rw [qC, qn] at hbig
  have hVin := H.Vin
  rw [qm, qn] at hVin
  have hVVo : q.V ≤ Vo := by
    have := H.big
    omega
  have hBLVo : q.BL + 2 * q.V + 2 ≤ Vo := by
    have h' := H.big
    have : 2 * (q.V + 1) ≤ (q.Jmax + 2) * (q.V + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hT1 := H.T1le
  rw [qT1] at hT1
  have hT2 := H.T2le
  rw [qT2] at hT2
  have mn1 : E.length * n + 1 ≤ Vo :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hT1
  have K1V : K1 ≤ Vo := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hT1
  have mL : E.length * Nat.size (n + 2) ^ c2 + 1 ≤ Vo :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hT2
  have K2V : K2 ≤ Vo := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hT2
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hCn : C * n ≤ C * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have hCC : C ≤ C * n := Nat.le_mul_of_pos_right _ (by omega)
  have hsz : Nat.size (n + 2) ≤ n + 2 := size_le_self _
  -- the layout
  refine r_seq (r_seq (r_addN B (2 + 2 * E.length) h1 h0 (by omega) ?_))
  refine r_seq (r_constN 100 (by omega) ?_)
  refine r_seq (r_addN (B + (2 + 2 * E.length)) 100 (by simp) (by simp) (by omega) ?_)
  have eHA : B + (2 + 2 * E.length) + 100 = q.HA := by omega
  rw [eHA]
  obtain ⟨σa, hσa⟩ : ∃ σa, σa = update (update (update σ 7 ((B + (2 + 2 * E.length) : ℕ) : ℤ)) 33
      ((100 : ℕ) : ℤ)) 7 (q.HA : ℤ) := ⟨_, rfl⟩
  rw [← hσa]
  have ga : ∀ a, a ≠ 7 → a ≠ 33 → σa a = σ a := by
    intro a _ _
    rw [hσa]; simp (disch := omega) only [update_of_ne]
  have a7 : σa 7 = q.HA := by rw [hσa, update_self]
  have a2' : σa 2 = n := (ga 2 (by omega) (by omega)).trans h2
  refine r_seq (r_mul (by rw [a2', ← Nat.cast_mul, Int.natAbs_natCast]; omega) ?_)
  have emul : σa 2 * σa 2 = ((n * n : ℕ) : ℤ) := by rw [a2', Nat.cast_mul]
  rw [emul]
  obtain ⟨τ0, hτ0⟩ : ∃ τ0, τ0 = update σa 33 ((n * n : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ0]
  have g0 : ∀ a, a ≠ 7 → a ≠ 33 → τ0 a = σ a := fun a h h' => by
    rw [hτ0, update_of_ne h']; exact ga a h h'
  have z7 : τ0 7 = q.HA := by rw [hτ0, update_of_ne (by omega)]; exact a7
  refine r_seq (r_addN q.HA (n * n) z7 (by rw [hτ0, update_self]) (by omega) ?_)
  have ePA : q.HA + n * n = q.PA := by omega
  rw [ePA]
  refine r_seq (r_addN q.PA n (update_self _ _ _) (by
    simp (disch := omega) only [update_of_ne]; rw [g0 2 (by omega) (by omega)]; exact h2)
    (by omega) ?_)
  have eSZ : q.PA + n = q.SZ := by omega
  rw [eSZ]
  refine r_seq (r_addN q.SZ n (update_self _ _ _) (by
    simp (disch := omega) only [update_of_ne]; rw [g0 2 (by omega) (by omega)]; exact h2)
    (by omega) ?_)
  have eDG : q.SZ + n = q.DG := by omega
  rw [eDG]
  refine r_seq (r_addN q.DG n (update_self _ _ _) (by
    simp (disch := omega) only [update_of_ne]; rw [g0 2 (by omega) (by omega)]; exact h2)
    (by omega) ?_)
  have eFC : q.DG + n = q.FC := by omega
  rw [eFC]
  refine r_seq (r_addN n n (by
    simp (disch := omega) only [update_of_ne]; rw [g0 2 (by omega) (by omega)]; exact h2) (by
    simp (disch := omega) only [update_of_ne]; rw [g0 2 (by omega) (by omega)]; exact h2)
    (by omega) ?_)
  refine r_seq (r_addN q.FC (n + n) (by simp (disch := omega) only [update_of_ne, update_self])
    (update_self _ _ _) (by omega) ?_)
  have eBS : q.FC + (n + n) = q.BS := by omega
  rw [eBS]
  refine r_seq (r_addN q.BS (n + n) (update_self _ _ _)
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_constN 8 (by omega) ?_)
  refine r_addN (q.BS + (n + n)) 8 (by simp (disch := omega) only [update_of_ne, update_self])
    (update_self _ _ _) (by omega) ?_
  have eBL : q.BS + (n + n) + 8 = q.BL := by omega
  rw [eBL]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update (update (update (update (update
      τ0 8 (q.PA : ℤ)) 9 (q.SZ : ℤ)) 10 (q.DG : ℤ)) 11 (q.FC : ℤ)) 33 ((n + n : ℕ) : ℤ)) 12
      (q.BS : ℤ)) 23 ((q.BS + (n + n) : ℕ) : ℤ)) 34 ((8 : ℕ) : ℤ)) 23 (q.BL : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 7 → a ≠ 8 → a ≠ 9 → a ≠ 10 → a ≠ 11 → a ≠ 12 → a ≠ 23 → a ≠ 33 → a ≠ 34 →
      τ a = σ a := by
    intro a _ _ _ _ _ _ _ _ _
    rw [hτ]; simp (disch := omega) only [update_of_ne]
    exact g0 a (by omega) (by omega)
  have l7 : τ 7 = q.HA := by
    rw [hτ]; simp (disch := omega) only [update_of_ne]; exact z7
  have l8 : τ 8 = q.PA := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have l9 : τ 9 = q.SZ := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have l10 : τ 10 = q.DG := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have l11 : τ 11 = q.FC := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have l12 : τ 12 = q.BS := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have l23 : τ 23 = q.BL := by rw [hτ, update_self]
  clear hτ g0 hτ0 emul hσa ga z7 a7 a2'
  have s2 : τ 2 = n := (g 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans h2
  have s3 : τ 3 = ((1 : ℕ) : ℤ) := (g 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).trans h3
  have s4 : τ 4 = E.length := (g 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).trans h4
  have s5 : τ 5 = ((0 : ℕ) : ℤ) := (g 5 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).trans h5
  have s18 : τ 18 = (B + 3 : ℕ) := (g 18 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).trans h18
  have s19 : τ 19 = (2 * E.length : ℕ) := (g 19 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)).trans h19
  have hZ : Z ≤ Vo := by omega
  refine r_seq (bounds_spec (n := n) (m := E.length) (V := q.V) (T1 := q.T1) (T2 := q.T2) hn2 hW
    qV qT1 qT2 (by omega) (by omega) (by rw [qT1]; exact hT1) (by rw [qT2]; exact hT2)
    mn1 mL K1V K2V (by omega) (by omega) s2 s3 s4 s5
    (fun t1 τ5 ht1 v13 v14 v15 n16 v17 R => ?_))
  -- the registers before the matrix
  have r2' : τ5 2 = n := (R 2 (by omega) (by omega)).trans s2
  have r3' : τ5 3 = ((1 : ℕ) : ℤ) := (R 3 (by omega) (by omega)).trans s3
  have r4' : τ5 4 = E.length := (R 4 (by omega) (by omega)).trans s4
  have r5' : τ5 5 = ((0 : ℕ) : ℤ) := (R 5 (by omega) (by omega)).trans s5
  have r7' : τ5 7 = q.HA := (R 7 (by omega) (by omega)).trans l7
  have r18' : τ5 18 = (B + 3 : ℕ) := (R 18 (by omega) (by omega)).trans s18
  -- memory is untouched above the registers
  have mem : ∀ a, 128 ≤ a → τ5 a = σ a := fun a ha =>
    (R a (by omega) (by omega)).trans (g a (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
  refine matrix_spec (n := n) (HA := q.HA) (B := B) (E := E) r2' r3' r4' r7' r18'
    (emem_congr hE (fun x hx => mem _ (by omega))) hEn (by omega) (by omega) (by omega)
    (fun a ha => (mem _ (by omega)).trans (hz _ (by omega)))
    (fun t2 σ4 ht2 m1 m0 fr => ?_)
  have P : ∀ a, a < 33 → σ4 a = τ5 a := fun a ha => fr a (Or.inl ha) (Or.inl (by omega))
  have R' : ∀ a, a < 13 ∨ (18 ≤ a ∧ a < 33) → σ4 a = τ a := fun a ha =>
    (P a (by omega)).trans (R a (by omega) (by omega))
  refine hQ _ _ (by unfold setupCost; omega) ?_ ((R' 23 (by omega)).trans l23) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [qn]; exact (P 2 (by omega)).trans r2'
    · exact (P 3 (by omega)).trans r3'
    · rw [qm]; exact (P 4 (by omega)).trans r4'
    · exact (P 5 (by omega)).trans r5'
    · exact (P 7 (by omega)).trans r7'
    · exact (R' 8 (by omega)).trans l8
    · exact (R' 9 (by omega)).trans l9
    · exact (R' 10 (by omega)).trans l10
    · exact (R' 11 (by omega)).trans l11
    · exact (R' 12 (by omega)).trans l12
    · exact (P 13 (by omega)).trans v13
    · exact (P 14 (by omega)).trans v14
    · exact (P 15 (by omega)).trans v15
    · rw [qC, qn]; exact (P 16 (by omega)).trans n16
    · exact (P 17 (by omega)).trans v17
    · rw [qB]; exact (P 18 (by omega)).trans r18'
    · rw [qm]; exact (R' 19 (by omega)).trans s19
    · rw [qB, qE]
      exact emem_congr hE (fun x hx => by
        rw [fr _ (Or.inr (by omega)) (Or.inl (by omega))]; exact mem _ (by omega))
    · rw [qn, qE]; exact m1
    · rw [qn, qE]; exact m0
  · intro a ha
    rw [fr a (Or.inr (by omega)) (Or.inr (by omega)), mem a (by omega)]
    exact hz a (by omega)

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_setup_spec := @MinDegST.Driver.chk_setup_spec
