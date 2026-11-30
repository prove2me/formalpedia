-- Prove2me | solution 3 for Mandelbrot.quarter_parabolic_frontier
-- status  : ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-11-29T02:06:56.782721+00:00
-- url     : https://prove2.me/submissions/dc911273-a57d-429e-9dcf-fc0b1f165763

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets


/-!
# The ConLeche axiomatic core: ZF⁻ plus an ω-chain of Grothendieck universes

Verbatim transcription of `ConLeche/SetTheory/Core.lean` (leanprover/con-leche,
commit `4d3983423b57b7aa127118e1677517e5b40b959e`), with the file's four
`Subset` lemmas lifted out as separate theorem items of the mission (they are
the file's theorems, not its definitions).

The `SetTheory` class below is the *entire* axiomatic interface of the
ConLeche consistency proof; every operator and law the model construction
uses is *derived* from it, never assumed.

The set-theoretic axioms are **extensionality, pairing, union, power set,
regularity, the replacement scheme, and an ω-chain of Grothendieck
universes** `univChain 0 ∈ univChain 1 ∈ …` — universehood stated as the
matrix of Tarski's Axiom A (A. Tarski, *Über unerreichbare Kardinalzahlen*,
Fund. Math. 30 (1938), 68–89) strengthened with a transitivity clause, i.e.
as Grothendieck universes (SGA 4, Exp. I, Appendix).  Infinity and choice
are derivable and therefore absent.
-/

namespace ConLeche

universe u

/-- `y` and `u` are equinumerous: some (meta-level) function restricts to
a bijection from the members of `y` onto the members of `u`.  This is the
notion Tarski's Axiom A is stated with; using a Lean-level function keeps
ordered pairs out of the core (a first-order presentation instead
describes set-level bijections by formulas). -/
def Equinumerous {V : Type u} (mem : V → V → Prop) (y u : V) : Prop :=
  ∃ f : V → V,
    (∀ z, mem z y → mem (f z) u) ∧
    (∀ z z', mem z y → mem z' y → f z = f z' → z = z') ∧
    (∀ w, mem w u → ∃ z, mem z y ∧ f z = w)

/-- The matrix of Tarski's Axiom A (Tarski 1938), strengthened with the
transitivity clause: `u` is a Grothendieck universe (SGA 4, Exp. I,
Appendix).  The four clauses, in order:

1. *transitivity*: members of members are members — the clause that
   distinguishes a Grothendieck universe from a bare Tarski one;
2. *subsets of members are members*;
3. *power sets stay inside*: some member contains all subsets of a
   member (with clause 2 this makes `power y` itself a member);
4. *inaccessibility*: a subset of `u` is equinumerous with `u` or a
   member. -/
def IsTGUniverse {V : Type u} (mem : V → V → Prop) (u : V) : Prop :=
  (∀ y z, mem y u → mem z y → mem z u) ∧
  (∀ y z, mem y u → (∀ w, mem w z → mem w y) → mem z u) ∧
  (∀ y, mem y u → ∃ p, mem p u ∧ ∀ z, (∀ w, mem w z → mem w y) → mem z p) ∧
  (∀ y, (∀ w, mem w y → mem w u) → Equinumerous mem y u ∨ mem y u)

/-- A model of set theory of exactly the strength the ConLeche checker needs:
membership, the six ZF⁻ axioms (extensionality, pairing, union, power
set, regularity, Lean-level replacement), and an ω-chain of
Grothendieck universes.  Infinity is derivable; choice is inherited
from the meta-logic (`Classical.choice`). -/
class SetTheory (V : Type u) where
  /-- Set membership. -/
  Mem : V → V → Prop
  /-- Extensionality: sets with the same members are equal. -/
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  /-- Pairing: the unordered pair. -/
  upair : V → V → V
  /-- Characterization of the unordered pair. -/
  mem_upair : ∀ {z a b : V}, Mem z (upair a b) ↔ z = a ∨ z = b
  /-- Union: the union of the members. -/
  sUnion : V → V
  /-- Characterization of the union. -/
  mem_sUnion : ∀ {z x : V}, Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y
  /-- Power set. -/
  power : V → V
  /-- Characterization of the power set: members are the subsets. -/
  mem_power : ∀ {z x : V}, Mem z (power x) ↔ ∀ w, Mem w z → Mem w x
  /-- Regularity: every nonempty set has an `∈`-minimal member. -/
  regularity : ∀ x : V, (∃ y, Mem y x) → ∃ y, Mem y x ∧ ¬ ∃ z, Mem z y ∧ Mem z x
  /-- Replacement, as a Lean-level scheme: the image of a set under an
  arbitrary function `V → V`. -/
  image : (V → V) → V → V
  /-- Characterization of the replacement image. -/
  mem_image : ∀ {f : V → V} {a z : V}, Mem z (image f a) ↔ ∃ w, Mem w a ∧ z = f w
  /-- An ω-chain of Grothendieck universes: the sets interpreting the
  universe tower (Carneiro's ω-many inaccessibles; intended model
  `V_{κ n}`). -/
  univChain : Nat → V
  /-- The chain increases strictly: each universe is a member of the
  next. -/
  univChain_mem : ∀ n : Nat, Mem (univChain n) (univChain (n + 1))
  /-- Each chain member is a Grothendieck universe (Tarski's Axiom A
  matrix with transitivity, `IsTGUniverse`). -/
  univChain_tg : ∀ n : Nat, IsTGUniverse Mem (univChain n)

namespace SetTheory

@[inherit_doc] scoped infix:50 " ∈ˢ " => Mem

variable {V : Type u} [SetTheory V]

/-- Subset, from membership. -/
protected def Subset (x y : V) : Prop := ∀ z, z ∈ˢ x → z ∈ˢ y

@[inherit_doc] scoped infix:50 " ⊆ˢ " => SetTheory.Subset

end SetTheory

end ConLeche

namespace ConLeche.SetTheory

universe u

theorem Subset.refl {V : Type u} [ConLeche.SetTheory V] (x : V) : x ⊆ˢ x :=
  fun _ hz => hz

theorem Subset.trans {V : Type u} [ConLeche.SetTheory V] {x y z : V}
    (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ z) : x ⊆ˢ z :=
  fun w hw => h₂ w (h₁ w hw)

theorem Subset.antisymm {V : Type u} [ConLeche.SetTheory V] {x y : V}
    (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ x) : x = y :=
  ext fun z => ⟨h₁ z, h₂ z⟩

theorem mem_power_iff_subset {V : Type u} [ConLeche.SetTheory V] {z x : V} :
    z ∈ˢ power x ↔ z ⊆ˢ x :=
  mem_power

end ConLeche.SetTheory


open Topology Set Function Filter Bornology Metric MeasureTheory

theorem solution :
    (1 / 4 : ℂ) ∈ frontier Mandelbrot.mandelbrotSet ∧
      ∃ ζ : ℂ, (fun z ↦ z ^ 2 + 1 / 4) ζ = ζ ∧ deriv (fun z ↦ z ^ 2 + 1 / 4) ζ = 1 := by
  refine ⟨?_, (1 / 2 : ℂ), by norm_num, ?_⟩
  · rw [frontier_eq_closure_inter_closure]
    constructor
    · have hM : (1 / 4 : ℂ) ∈ Mandelbrot.mandelbrotSet := by
        show ¬Tendsto (fun k : ℕ => (fun z : ℂ => z ^ 2 + 1 / 4)^[k] 0) atTop (cobounded ℂ)
        intro hT
        have hb : ∀ k : ℕ,
            0 ≤ (fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 ∧
              (fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 ≤ 1 / 2 := by
          intro k
          induction k with
          | zero =>
            rw [Function.iterate_zero_apply]
            constructor <;> linarith
          | succ n ih =>
            obtain ⟨h0, h1⟩ := ih
            have h2 : ((fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[n] 0) ^ 2 ≤ 1 / 4 := by nlinarith
            rw [Function.iterate_succ_apply']
            constructor
            · linarith [sq_nonneg ((fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[n] 0)]
            · linarith
        have key : ∀ k : ℕ,
            (fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))^[k] 0
              = (((fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 : ℝ) : ℂ) := by
          intro k
          induction k with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            push_cast
            ring
        have hnorm : ∀ k : ℕ, ‖(fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))^[k] 0‖
            = (fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 := by
          intro k
          rw [key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb k).1]
        have hS : (Metric.ball (0 : ℂ) 1)ᶜ ∈ cobounded ℂ :=
          Bornology.isBounded_def.1 (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
        have hEv := hT.eventually_mem hS
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, sub_zero, not_lt] at hEv
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEv
        have h1N : 1 ≤ ‖(fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))^[N] 0‖ := hN N (le_refl N)
        rw [hnorm N] at h1N
        exact absurd h1N (by linarith [(hb N).2])
      exact subset_closure hM
    · have hco : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [Metric.mem_closure_iff]
      intro eps heps
      have htpos : 0 < eps / 2 := by linarith
      refine ⟨(((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [Set.mem_compl_iff]
        show ¬ ¬ Tendsto
            (fun k : ℕ => (fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0)
            atTop (cobounded ℂ)
        rw [not_not]
        have hstep : ∀ x : ℝ, x ^ 2 + 1 / 4 ≥ x := fun x => by
          nlinarith [sq_nonneg (x - 1 / 2)]
        have hge : ∀ k : ℕ,
            (k : ℝ) * (eps / 2) ≤ (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 := by
          intro k
          induction k with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            have hsplit : ((n + 1 : ℕ) : ℝ) * (eps / 2) = (n : ℝ) * (eps / 2) + eps / 2 := by
              rw [Nat.cast_add]
              ring
            linarith [hstep ((fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[n] 0), ih, hsplit]
        have key : ∀ k : ℕ,
            (fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0
              = (((fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 : ℝ) : ℂ) := by
          intro k
          induction k with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            push_cast
            ring
        have hnorm : ∀ k : ℕ,
            ‖(fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0‖
              = (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 := by
          intro k
          have hk0 : 0 ≤ (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 := by
            have hk1 : 0 ≤ (k : ℝ) * (eps / 2) := mul_nonneg (Nat.cast_nonneg k) htpos.le
            have := hge k
            linarith
          rw [key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
        have hT2 : Tendsto
            (fun k : ℕ => ‖(fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0‖)
            atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro y
          obtain ⟨n, hn⟩ := exists_nat_gt (y / (eps / 2))
          refine ⟨n + 1, fun a ha => ?_⟩
          have hna : ((n : ℝ) + 1) ≤ (a : ℝ) := by exact_mod_cast ha
          have hsplit : ((n : ℝ) + 1) * (eps / 2) = (n : ℝ) * (eps / 2) + eps / 2 := by ring
          have hy : y / (eps / 2) * (eps / 2) < (n : ℝ) * (eps / 2) :=
            mul_lt_mul_of_pos_right hn htpos
          have h3 : y / (eps / 2) * (eps / 2) = y := div_mul_cancel₀ y (ne_of_gt htpos)
          have hchain : ((n : ℝ) + 1) * (eps / 2) ≤ (a : ℝ) * (eps / 2) :=
            mul_le_mul_of_nonneg_right hna htpos.le
          have hnorma := hnorm a
          have hgea := hge a
          linarith [hnorma, hgea, hy, h3, hsplit, hchain]
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro s hs
        obtain ⟨r, hr1, hsub⟩ := (Bornology.IsCobounded.compl hs).subset_ball_lt 1 (0 : ℂ)
        obtain ⟨n, hn⟩ := exists_nat_gt (r / (eps / 2))
        have hnn : r < ((n : ℝ) * (eps / 2)) := by
          have h4 := mul_lt_mul_of_pos_right hn htpos
          have h5 : r / (eps / 2) * (eps / 2) = r := div_mul_cancel₀ r (ne_of_gt htpos)
          linarith
        refine Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩
        have hnk : ((n : ℝ) * (eps / 2)) ≤ ((k : ℝ) * (eps / 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) htpos.le
        have hnb : r < (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 :=
          by linarith [hnorm k, hge k, hnk, hnn]
        have hnotin : (fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0 ∉
            Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_eq_norm, sub_zero, hnorm k]
          exact not_lt.2 hnb.le
        by_contra hc
        exact hnotin (hsub hc)
      · have hdist : dist ((1 / 4 : ℂ)) (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ) = eps / 2 := by
          rw [dist_eq_norm, ← hco, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          norm_num
        rw [hdist]
        linarith
  · have hpow := hasDerivAt_pow 2 (1 / 2 : ℂ)
    have hadd : HasDerivAt (fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))
        ((2 : ℂ) * (1 / 2 : ℂ) ^ 1) (1 / 2 : ℂ) := (hasDerivAt_add_const_iff (1 / 4 : ℂ)).2 hpow
    rw [hadd.deriv]
    norm_num
