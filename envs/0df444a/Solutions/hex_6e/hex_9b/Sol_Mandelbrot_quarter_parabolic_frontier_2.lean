-- Prove2me | solution 2 for Mandelbrot.quarter_parabolic_frontier
-- status  : ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-11-29T01:44:29.944149+00:00
-- url     : https://prove2.me/submissions/ee719698-d492-4ad9-8081-9314f8812f30

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

namespace ConLeche

universe u

/-- `y` and `u` are equinumerous: some (meta-level) function restricts to
a bijection from the members of `y` onto the members of `u`.  This is the
notion Tarski's Axiom A is stated with; using a Lean-level function keeps
ordered pairs out of the core (a first-order presentation instead
describes set-level bijections by formulas).  For the intended models this is
equivalent: a set-level bijection yields a meta-level one by choice, and
the axiom's disjunction is only ever *used* by refuting this side via a
diagonal argument (`Derive/Universe.lean`). -/
def Equinumerous {V : Type u} (mem : V → V → Prop) (y u : V) : Prop :=
  ∃ f : V → V,
    (∀ z, mem z y → mem (f z) u) ∧
    (∀ z z', mem z y → mem z' y → f z = f z' → z = z') ∧
    (∀ w, mem w u → ∃ z, mem z y ∧ f z = w)

/-- The matrix of Tarski's Axiom A (Tarski 1938), strengthened with the
transitivity clause: `u` is a Grothendieck universe (SGA 4, Exp. I,
Appendix).  The four clauses, in order:

1. *transitivity*: members of members are members — the clause that
   distinguishes a Grothendieck universe from a bare Tarski one, and
   what makes the empty set fall out of regularity;
2. *subsets of members are members*;
3. *power sets stay inside*: some member contains all subsets of a
   member (with clause 2 this makes `power y` itself a member);
4. *inaccessibility*: a subset of `u` is equinumerous with `u` or a
   member.  Dropping the equinumerosity disjunct is **inconsistent**
   (`u ⊆ u` would force `u ∈ u`, against regularity). -/
def IsTGUniverse {V : Type u} (mem : V → V → Prop) (u : V) : Prop :=
  (∀ y z, mem y u → mem z y → mem z u) ∧
  (∀ y z, mem y u → (∀ w, mem w z → mem w y) → mem z u) ∧
  (∀ y, mem y u → ∃ p, mem p u ∧ ∀ z, (∀ w, mem w z → mem w y) → mem z p) ∧
  (∀ y, (∀ w, mem w y → mem w u) → Equinumerous mem y u ∨ mem y u)

/-- A model of set theory of exactly the strength the checker needs:
membership, the six ZF⁻ axioms (extensionality, pairing, union, power
set, regularity, Lean-level replacement), and an ω-chain of
Grothendieck universes.  Infinity is derivable; choice is inherited
from the meta-logic (`Classical.choice`); see the module docstring. -/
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
  universe tower (Carneiro's ω-many inaccessibles, op. cit.;
  intended model `V_{κ n}`). -/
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

theorem Subset.refl (x : V) : x ⊆ˢ x := fun _ hz => hz

theorem Subset.trans {x y z : V} (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ z) : x ⊆ˢ z :=
  fun w hw => h₂ w (h₁ w hw)

theorem Subset.antisymm {x y : V} (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ x) : x = y :=
  ext fun z => ⟨h₁ z, h₂ z⟩

theorem mem_power_iff_subset {z x : V} : z ∈ˢ power x ↔ z ⊆ˢ x := mem_power

end SetTheory

end ConLeche

universe u

open Cardinal Order ZFSet

namespace ConLecheBridge
/-- **Carneiro's hypothesis**, transcribed verbatim from
`Lean4LeanModel/Consistency.lean` (lean4lean-model, pinned in
`_tmp/lean4lean-model`; Mathlib `v4.30.0` there, `v4.33.0` here — the
definition of `Cardinal.IsInaccessible` is the same structure in both):

> There are `ω` inaccessible cardinals: a strictly increasing
> `ℕ`-indexed sequence of them, one to interpret each Lean universe
> `Sort 0, Sort 1, ...`.

His consistency theorem is
`theorem consistency (_ : OmegaInaccessibles.{u}) {env : VEnv} (_ : env.WF) (U : Nat) :
  ¬ ∃ e, env.HasType U [] e Term.false`. -/
def OmegaInaccessibles : Prop :=
  ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible

/-! ### `V_ κ` is a Grothendieck universe in Tarski's form, for `κ` inaccessible -/

variable {κ : Cardinal.{u}}

/-- A subset of `V_ κ.ord` of cardinality `< κ` has rank `< κ.ord`:
regularity of `κ` bounds the least strict upper bound of `< κ` many
ordinals below `κ.ord`. -/
theorem rank_lt_ord_of_card_lt (hκ : κ.IsRegular) {y : ZFSet.{u}}
    (hy : y ⊆ V_ κ.ord) (hc : y.card < κ) : y.rank < κ.ord := by
  let e : y ≃ Shrink.{u} y := equivShrink _
  let f : Shrink.{u} y → Ordinal.{u} := fun z => rank (e.symm z).1
  have hlt : ⨆ z, f z + 1 < κ.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof (by rwa [hκ.cof_ord]) fun z =>
      mem_vonNeumann.mp (hy (e.symm z).2)
  refine lt_of_le_of_lt ?_ hlt
  rw [rank_le_iff]
  intro z hz
  have := Ordinal.lt_iSup_add_one f (e ⟨z, hz⟩)
  simpa [f, e] using this

/-- Below an inaccessible, the beth function stays below it. -/
theorem preBeth_lt_of_lt_ord (hκ : κ.IsInaccessible) :
    ∀ {a : Ordinal.{u}}, a < κ.ord → preBeth a < κ := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero => intro _; rw [preBeth_zero]; exact hκ.pos
  | add_one a ih =>
    intro h
    rw [preBeth_add_one]
    exact hκ.isStrongLimit.isStrongPrelimit (ih ((lt_add_one a).trans h))
  | limit a ha ih =>
    intro h
    rw [preBeth_limit ha.isSuccPrelimit]
    refine Cardinal.lift_iSup_lt_of_lt_cof_ord ?_ fun b => ih b b.2 (b.2.trans h)
    rw [hκ.isRegular.lift.cof_ord, Cardinal.mk_Iio_ordinal, lift_lift, lift_lt]
    exact lt_ord.mp h

/-- `|V_ κ| = κ` for `κ` inaccessible. -/
theorem card_vonNeumann_ord (hκ : κ.IsInaccessible) : card (V_ κ.ord) = κ := by
  rw [card_vonNeumann]
  refine le_antisymm ?_ (le_preBeth_ord κ)
  rw [preBeth_limit (isSuccLimit_ord hκ.aleph0_lt.le).isSuccPrelimit]
  exact ciSup_le' fun b => (preBeth_lt_of_lt_ord hκ b.2).le

/-- A subset of `V_ κ` that is not a member has the cardinality of
`V_ κ`. -/
theorem card_eq_of_not_rank_lt (hκ : κ.IsInaccessible) {y : ZFSet.{u}}
    (hy : y ⊆ V_ κ.ord) (hr : ¬ y.rank < κ.ord) : card y = card (V_ κ.ord) := by
  refine le_antisymm (card_mono hy) ?_
  rw [card_vonNeumann_ord hκ]
  exact not_lt.mp fun h => hr (rank_lt_ord_of_card_lt hκ.isRegular hy h)

/-- Equal cardinality gives ConLeche's meta-level equinumerosity: a global
function `ZFSet → ZFSet` that restricts to a bijection. -/
theorem equinumerous_of_card_eq {y s : ZFSet.{u}} (h : card y = card s) :
    ConLeche.Equinumerous (· ∈ ·) y s := by
  obtain ⟨e'⟩ := Cardinal.eq.mp h
  let e : y ≃ s := (equivShrink _).trans (e'.trans (equivShrink _).symm)
  classical
  refine ⟨fun z => if hz : z ∈ y then (e ⟨z, hz⟩).1 else z, ?_, ?_, ?_⟩
  · intro z hz
    simp only [hz, ↓reduceDIte]
    exact (e ⟨z, hz⟩).2
  · intro z z' hz hz' hzz'
    simp only [hz, hz', ↓reduceDIte] at hzz'
    have := e.injective (Subtype.ext hzz')
    exact congrArg Subtype.val this
  · intro w hw
    refine ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, ?_⟩
    simp only [(e.symm ⟨w, hw⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **`V_ κ` is a Grothendieck universe in Tarski's form** (ConLeche's
`IsTGUniverse`) for every inaccessible `κ`. -/
theorem isTGUniverse_vonNeumann (hκ : κ.IsInaccessible) :
    ConLeche.IsTGUniverse (· ∈ ·) (V_ κ.ord) := by
  have hlim : IsSuccLimit κ.ord := isSuccLimit_ord hκ.aleph0_lt.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- transitivity
    intro y z (hy : y ∈ V_ κ.ord) (hz : z ∈ y)
    exact isTransitive_vonNeumann _ y hy hz
  · -- subsets of members are members
    intro y z (hy : y ∈ V_ κ.ord) hzy
    exact mem_vonNeumann_of_subset (fun w hw => hzy w hw) hy
  · -- power sets stay inside
    intro y (hy : y ∈ V_ κ.ord)
    refine ⟨powerset y, ?_, fun z hz => mem_powerset.mpr fun w hw => hz w hw⟩
    show powerset y ∈ V_ κ.ord
    rw [mem_vonNeumann, rank_powerset]
    exact hlim.succ_lt (mem_vonNeumann.mp hy)
  · -- Tarski's clause: a subset is a member or equinumerous
    intro y hy
    have hy' : y ⊆ V_ κ.ord := fun w hw => hy w hw
    by_cases hr : y.rank < κ.ord
    · exact Or.inr (mem_vonNeumann.mpr hr)
    · exact Or.inl (equinumerous_of_card_eq (card_eq_of_not_rank_lt hκ hy' hr))

/-! ### The `ConLeche.SetTheory` instance on `ZFSet` -/

set_option warn.classDefReducibility false in
/-- ConLeche's set theory on Mathlib's `ZFSet.{u}`, from any strictly
increasing sequence of inaccessibles: the ZF⁻ fields are Mathlib's
(`ZFSet.ext`, pairs, `⋃₀`, `powerset`, `mem_wf`, `image` under
`Classical.allZFSetDefinable`), and `univChain n := V_ (κ n).ord`. -/
noncomputable def setTheoryOfChain (κ : ℕ → Cardinal.{u}) (hmono : StrictMono κ)
    (hinacc : ∀ n, (κ n).IsInaccessible) : ConLeche.SetTheory ZFSet.{u} where
  Mem := (· ∈ ·)
  ext h := ZFSet.ext h
  upair a b := {a, b}
  mem_upair := mem_pair
  sUnion := ZFSet.sUnion
  mem_sUnion := mem_sUnion
  power := powerset
  mem_power := mem_powerset
  regularity x h := by
    obtain ⟨y, hy, hmin⟩ := mem_wf.has_min {y | y ∈ x} h
    exact ⟨y, hy, fun ⟨z, hzy, hzx⟩ => hmin z hzx hzy⟩
  image f := @ZFSet.image f (Classical.allZFSetDefinable _)
  mem_image := by
    intro f a z
    rw [@mem_image f (Classical.allZFSetDefinable _)]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  univChain n := V_ (κ n).ord
  univChain_mem n := vonNeumann_mem_of_lt (ord_lt_ord.mpr (hmono (Nat.lt_succ_self n)))
  univChain_tg n := isTGUniverse_vonNeumann (hinacc n)

set_option warn.classDefReducibility false in
/-- ConLeche's set theory on `ZFSet.{u}` under Carneiro's hypothesis. -/
noncomputable def setTheoryOfCarneiro (h : OmegaInaccessibles.{u}) : ConLeche.SetTheory ZFSet.{u} :=
  setTheoryOfChain (Classical.choose h) (Classical.choose_spec h).1 (Classical.choose_spec h).2

/-- **Carneiro's hypothesis implies ConLeche's.**  `ω` strongly inaccessible
cardinals (lean4lean-model's `OmegaInaccessibles`) give a model of
ConLeche's `SetTheory` interface — on Mathlib's `ZFSet.{u}`, with the
universe chain `V_ (κ n).ord`. -/
theorem carneiro_implies_conleche :
    OmegaInaccessibles.{u} → Nonempty (Σ V : Type (u + 1), ConLeche.SetTheory V) :=
  fun h => ⟨⟨ZFSet.{u}, setTheoryOfCarneiro h⟩⟩
end ConLecheBridge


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
