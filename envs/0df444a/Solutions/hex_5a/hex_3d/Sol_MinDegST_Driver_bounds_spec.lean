-- Prove2me | solution 1 for MinDegST.Driver.bounds_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:28:49.473644+00:00
-- url     : https://prove2.me/submissions/e32c7597-2101-4e41-b939-933f6b699d34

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

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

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

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_div {d a b : ℕ} (hv : (σ a / σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a / σ b))) :
    Runs V (.div d a b) σ Q := ⟨1, _, .div d a b σ hv, h⟩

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

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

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

lemma mulPow_spec {Vo d x a y : ℕ} (hdx : d ≠ x) (hy : 1 ≤ y) :
    ∀ (t : ℕ) {σ : Regs} {Q : ℕ → Regs → Prop}, σ d = a → σ x = y → a * y ^ t ≤ Vo →
      (∀ σ', σ' d = ((a * y ^ t : ℕ) : ℤ) → (∀ z, z ≠ d → σ' z = σ z) → Q t σ') →
      Runs Vo (mulPow d x t) σ Q := by
  intro t
  induction t with
  | zero =>
    intro σ Q hd _ _ hQ
    exact r_skip (hQ σ (by simpa using hd) (fun _ _ => rfl))
  | succ t ih =>
    intro σ Q hd hx hV hQ
    have h1 : a * y ^ t ≤ a * y ^ (t + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by omega))
    refine r_seq (ih hd hx (le_trans h1 hV) (fun σ1 e1 f1 => ?_))
    have ex : σ1 x = y := (f1 x hdx.symm).trans hx
    have em : σ1 d * σ1 x = ((a * y ^ (t + 1) : ℕ) : ℤ) := by
      rw [e1, ex, ← Nat.cast_mul]; congr 1; ring
    refine r_mul (by rw [em, Int.natAbs_natCast]; exact hV) (hQ _ ?_ (fun z hz => ?_))
    · rw [update_self, em]
    · rw [update_of_ne hz]; exact f1 z hz

lemma size_loop_spec {Vo v : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h5 : σ 5 = ((0 : ℕ) : ℤ)) (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h34 : σ 34 = v) (h35 : σ 35 = 0)
    (h36 : σ 36 = 2) (hv : v ≤ Vo) (hs : Nat.size v ≤ Vo)
    (hQ : ∀ t σ', t ≤ 4 * Nat.size v + 1 → σ' 35 = (Nat.size v : ℤ) →
      (∀ z, z ≠ 34 → z ≠ 35 → σ' z = σ z) → Q t σ') :
    Runs Vo (.whilelt 5 34 sizeBody) σ Q := by
  refine r_while
    (fun τ => ∃ w c : ℕ, τ 34 = w ∧ τ 35 = c ∧ c + Nat.size w = Nat.size v ∧ w ≤ v ∧
      ∀ z, z ≠ 34 → z ≠ 35 → τ z = σ z)
    (fun τ => 4 * Nat.size (τ 34).toNat) ?_ ?_ ?_
  · exact ⟨v, 0, h34, by simpa using h35, by simp, le_rfl, fun _ _ _ => rfl⟩
  · rintro τ ⟨w, c, e34, e35, hc, hwv, hfr⟩ hlt
    rw [hfr 5 (by omega) (by omega), h5, e34] at hlt
    have hw : 0 < w := by exact_mod_cast hlt
    have hh := size_half hw
    have e36 : τ 36 = ((2 : ℕ) : ℤ) := by rw [hfr 36 (by omega) (by omega)]; exact h36
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [hfr 3 (by omega) (by omega)]; exact h3
    have ed : τ 34 / τ 36 = ((w / 2 : ℕ) : ℤ) := by rw [e34, e36]; norm_cast
    refine r_seq (r_div (by rw [ed, Int.natAbs_natCast]; omega) ?_)
    rw [ed]
    refine r_addN c 1 ?_ ?_ (by omega) ?_
    · rw [update_of_ne (by omega)]; exact e35
    · rw [update_of_ne (by omega)]; exact e3
    refine ⟨⟨w / 2, c + 1, ?_, by simp, by omega, by omega, fun z h1 h2 => ?_⟩, ?_⟩
    · rw [update_of_ne (by omega), update_self]
    · rw [update_of_ne h2, update_of_ne h1]; exact hfr z h1 h2
    · simp (disch := omega) only [update_of_ne, update_self]
      rw [e34, Int.toNat_natCast, Int.toNat_natCast]
      omega
  · rintro t τ ⟨w, c, e34, e35, hc, _, hfr⟩ hnlt ht
    rw [hfr 5 (by omega) (by omega), h5, e34] at hnlt
    have hw : w = 0 := by
      have : ¬ 0 < w := fun h => hnlt (by exact_mod_cast h)
      omega
    subst hw
    refine hQ _ _ ?_ (by rw [e35]; simp at hc; rw [hc]) hfr
    rw [h34, Int.toNat_natCast] at ht
    omega

set_option maxHeartbeats 2000000 in
theorem chk_bounds_spec {Vo n m W Z C K1 K2 c2 V T1 T2 : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}
    (hn : 2 ≤ n) (hW : 1 ≤ W)
    (hV : V = (2 * (n + m + 2)) ^ W + Z) (hT1e : T1 = K1 * (m * n + 1))
    (hT2e : T2 = K2 * (m * Nat.size (n + 2) ^ c2 + 1))
    (hVVo : V + 2 ≤ Vo) (h100 : 100 ≤ Vo) (hT1 : T1 ≤ Vo) (hT2 : T2 ≤ Vo)
    (mn1 : m * n + 1 ≤ Vo) (mL : m * Nat.size (n + 2) ^ c2 + 1 ≤ Vo)
    (K1V : K1 ≤ Vo) (K2V : K2 ≤ Vo) (CV : C ≤ Vo) (CnV : C * n ≤ Vo)
    (s2 : σ 2 = n) (s3 : σ 3 = ((1 : ℕ) : ℤ)) (s4 : σ 4 = m) (s5 : σ 5 = ((0 : ℕ) : ℤ))
    (hQ : ∀ t σ', t ≤ 4 * Nat.size (n + 2) + W + c2 + 30 → σ' 13 = (V : ℤ) → σ' 14 = (T1 : ℤ) → σ' 15 = (T2 : ℤ) →
      σ' 16 = ((C * n : ℕ) : ℤ) → σ' 17 = ((V + 1 : ℕ) : ℤ) →
      (∀ a, (a < 13 ∨ 18 ≤ a) → (a < 33 ∨ 39 ≤ a) → σ' a = σ a) → Q t σ') :
    Runs Vo (bounds W Z C K1 K2 c2) σ Q := by
  have hX : 2 * (n + m + 2) ≤ (2 * (n + m + 2)) ^ W := Nat.le_self_pow (by omega) _
  have hXW : (2 * (n + m + 2)) ^ W ≤ Vo := by omega
  have hZ : Z ≤ Vo := by omega
  have hsz : Nat.size (n + 2) ≤ n + 2 := size_le_self _
  unfold bounds
  refine r_seq (r_addN n m s2 s4 (by omega) ?_)
  refine r_seq (r_constN 2 (by omega) ?_)
  refine r_seq (r_addN (n + m) 2 (by simp (disch := omega) only [update_of_ne, update_self])
    (update_self _ _ _) (by omega) ?_)
  refine r_seq (r_addN (n + m + 2) (n + m + 2) (update_self _ _ _)
    (update_self _ _ _) (by omega) ?_)
  have eX : n + m + 2 + (n + m + 2) = 2 * (n + m + 2) := by omega
  rw [eX]
  refine r_seq (r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ?_)
  refine r_seq (mulPow_spec (a := 1) (y := 2 * (n + m + 2)) (by omega) (by omega) W
    (by simp) (by simp (disch := omega) only [update_of_ne, update_self])
    (by rw [Nat.one_mul]; exact hXW) (fun σ1 e1 f1 => ?_))
  rw [Nat.one_mul] at e1
  have k1 : ∀ a, a ≠ 13 → a ≠ 33 → a ≠ 34 → σ1 a = σ a := by
    intro a h h' h''
    rw [f1 a h]; simp (disch := omega) only [update_of_ne]
  refine r_seq (r_constN Z hZ ?_)
  refine r_seq (r_addN ((2 * (n + m + 2)) ^ W) Z (by
    rw [update_of_ne (by omega)]; exact e1) (update_self _ _ _) (by omega) ?_)
  rw [← hV]
  refine r_seq (r_addN V 1 (update_self _ _ _) (by
    simp (disch := omega) only [update_of_ne]; rw [k1 3 (by omega) (by omega) (by omega)]
    exact s3) (by omega) ?_)
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update σ1 34 (Z : ℤ)) 13 (V : ℤ)) 17
      ((V + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ1]
  have g1 : ∀ a, a ≠ 13 → a ≠ 17 → a ≠ 33 → a ≠ 34 → τ1 a = σ a := by
    intro a _ _ _ _
    rw [hτ1]; simp (disch := omega) only [update_of_ne]
    exact k1 a (by omega) (by omega) (by omega)
  have m13 : τ1 13 = V := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have m17 : τ1 17 = (V + 1 : ℕ) := by rw [hτ1, update_self]
  clear hτ1 k1 f1 e1
  have a2 : τ1 2 = n := (g1 2 (by omega) (by omega) (by omega) (by omega)).trans s2
  have a3 : τ1 3 = ((1 : ℕ) : ℤ) := (g1 3 (by omega) (by omega) (by omega) (by omega)).trans s3
  have a4 : τ1 4 = m := (g1 4 (by omega) (by omega) (by omega) (by omega)).trans s4
  -- clock of the first subroutine
  have mul1 : τ1 4 * τ1 2 = ((m * n : ℕ) : ℤ) := by rw [a4, a2, Nat.cast_mul]
  refine r_seq (r_mul (by rw [mul1, Int.natAbs_natCast]; omega) ?_)
  rw [mul1]
  refine r_seq (r_addN (m * n) 1 (update_self _ _ _) (by
    rw [update_of_ne (by omega)]; exact a3) mn1 ?_)
  simp only [update_idem]
  refine r_seq (r_constN K1 K1V ?_)
  have mul2 : ∀ w : ℤ, update (update τ1 34 w) 35 (K1 : ℤ) 35 *
      update (update τ1 34 w) 35 (K1 : ℤ) 34 = (K1 : ℤ) * w := by
    intro w
    simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mul (by
    rw [mul2, ← Nat.cast_mul, Int.natAbs_natCast]; exact hT1e ▸ hT1) ?_)
  rw [mul2, ← Nat.cast_mul, ← hT1e]
  -- the logarithm
  obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update (update (update τ1 34 ((m * n + 1 : ℕ) : ℤ)) 35
      (K1 : ℤ)) 14 (T1 : ℤ) := ⟨_, rfl⟩
  rw [← hτ2]
  have g2 : ∀ a, a ≠ 14 → a ≠ 34 → a ≠ 35 → τ2 a = τ1 a := by
    intro a _ _ _
    rw [hτ2]; simp (disch := omega) only [update_of_ne]
  have n14 : τ2 14 = T1 := by rw [hτ2, update_self]
  clear hτ2 mul2
  have b2 : τ2 2 = n := (g2 2 (by omega) (by omega) (by omega)).trans a2
  have b3 : τ2 3 = ((1 : ℕ) : ℤ) := (g2 3 (by omega) (by omega) (by omega)).trans a3
  refine r_seq (r_addN n 1 b2 b3 (by omega) ?_)
  refine r_seq (r_addN (n + 1) 1 (update_self _ _ _) (by
    rw [update_of_ne (by omega)]; exact b3) (by omega) ?_)
  simp only [update_idem]
  have en2 : n + 1 + 1 = n + 2 := rfl
  rw [en2]
  refine r_seq (r_constN 0 (Nat.zero_le _) ?_)
  refine r_seq (r_constN 2 (by omega) ?_)
  obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update (update τ2 34 ((n + 2 : ℕ) : ℤ)) 35
      ((0 : ℕ) : ℤ)) 36 ((2 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ3]
  have g3 : ∀ a, a ≠ 34 → a ≠ 35 → a ≠ 36 → τ3 a = τ2 a := by
    intro a _ _ _
    rw [hτ3]; simp (disch := omega) only [update_of_ne]
  refine r_seq (size_loop_spec (v := n + 2)
    ((g3 5 (by omega) (by omega) (by omega)).trans ((g2 5 (by omega) (by omega) (by omega)).trans
      ((g1 5 (by omega) (by omega) (by omega) (by omega)).trans s5)))
    ((g3 3 (by omega) (by omega) (by omega)).trans b3)
    (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self]; rfl)
    (by rw [hτ3, update_self]; rfl)
    (by omega) (by omega) (fun t1 σ2 ht1 e35 f2 => ?_))
  clear hτ3
  have k2 : ∀ a, a ≠ 14 → a ≠ 34 → a ≠ 35 → a ≠ 36 → σ2 a = τ1 a := fun a h h' h'' h''' =>
    (f2 a h' h'').trans ((g3 a h' h'' h''').trans (g2 a h h' h''))
  have c14 : σ2 14 = T1 := (f2 14 (by omega) (by omega)).trans
    ((g3 14 (by omega) (by omega) (by omega)).trans n14)
  have c4 : σ2 4 = m := (k2 4 (by omega) (by omega) (by omega) (by omega)).trans a4
  have c3 : σ2 3 = ((1 : ℕ) : ℤ) := (k2 3 (by omega) (by omega) (by omega) (by omega)).trans a3
  have c2' : σ2 2 = n := (k2 2 (by omega) (by omega) (by omega) (by omega)).trans a2
  -- clock of the second subroutine
  refine r_seq (r_copy ?_)
  rw [c4]
  have hlog : 1 ≤ Nat.size (n + 2) := Nat.size_pos.2 (by omega)
  refine r_seq (mulPow_spec (d := 37) (x := 35) (a := m) (y := Nat.size (n + 2))
    (by omega) hlog c2 (update_self _ _ _) (by rw [update_of_ne (by omega)]; exact e35)
    (by omega) (fun σ3 e37 f3 => ?_))
  have k3 : ∀ a, a ≠ 37 → σ3 a = σ2 a := fun a h => (f3 a h).trans (update_of_ne h _ _)
  refine r_seq (r_addN (m * Nat.size (n + 2) ^ c2) 1 e37
    ((k3 3 (by omega)).trans c3) mL ?_)
  refine r_seq (r_constN K2 K2V ?_)
  have mul3 : ∀ w : ℤ, update (update σ3 37 w) 38 (K2 : ℤ) 38 *
      update (update σ3 37 w) 38 (K2 : ℤ) 37 = (K2 : ℤ) * w := by
    intro w
    simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mul (by
    rw [mul3, ← Nat.cast_mul, Int.natAbs_natCast]; exact hT2e ▸ hT2) ?_)
  rw [mul3, ← Nat.cast_mul, ← hT2e]
  obtain ⟨τ4, hτ4⟩ : ∃ τ4, τ4 = update (update (update σ3 37
      ((m * Nat.size (n + 2) ^ c2 + 1 : ℕ) : ℤ)) 38 (K2 : ℤ)) 15 (T2 : ℤ) := ⟨_, rfl⟩
  rw [← hτ4]
  have g4 : ∀ a, a ≠ 15 → a ≠ 37 → a ≠ 38 → τ4 a = σ2 a := by
    intro a _ _ _
    rw [hτ4]; simp (disch := omega) only [update_of_ne]
    exact k3 a (by omega)
  have n15 : τ4 15 = T2 := by rw [hτ4, update_self]
  clear hτ4 mul3
  refine r_seq (r_constN C CV ?_)
  have mul4 : update τ4 34 (C : ℤ) 34 * update τ4 34 (C : ℤ) 2 = ((C * n : ℕ) : ℤ) := by
    rw [update_self, update_of_ne (by omega), g4 2 (by omega) (by omega) (by omega), c2',
      Nat.cast_mul]
  refine r_mul (by rw [mul4, Int.natAbs_natCast]; exact CnV) ?_
  rw [mul4]
  obtain ⟨τ5, hτ5⟩ : ∃ τ5, τ5 = update (update τ4 34 (C : ℤ)) 16 ((C * n : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ5]
  have g5 : ∀ a, a ≠ 16 → a ≠ 34 → τ5 a = τ4 a := by
    intro a h h'
    rw [hτ5, update_of_ne h, update_of_ne h']
  have n16 : τ5 16 = ((C * n : ℕ) : ℤ) := by rw [hτ5, update_self]
  clear hτ5 mul4
  refine hQ _ _ ?_ ?_ ?_ ((g5 15 (by omega) (by omega)).trans n15) n16 ?_ ?_
  · ring_nf at ht1 ⊢
    omega
  · rw [g5 13 (by omega) (by omega), g4 13 (by omega) (by omega) (by omega),
      k2 13 (by omega) (by omega) (by omega) (by omega)]; exact m13
  · rw [g5 14 (by omega) (by omega), g4 14 (by omega) (by omega) (by omega)]; exact c14
  · rw [g5 17 (by omega) (by omega), g4 17 (by omega) (by omega) (by omega),
      k2 17 (by omega) (by omega) (by omega) (by omega)]; exact m17
  · intro a h h'
    rw [g5 a (by omega) (by omega), g4 a (by omega) (by omega) (by omega),
      k2 a (by omega) (by omega) (by omega) (by omega),
      g1 a (by omega) (by omega) (by omega) (by omega)]

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_bounds_spec := @MinDegST.Driver.chk_bounds_spec
