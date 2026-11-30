-- Prove2me | solution 1 for ApproxNashSet.epsArgMin_iff
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T11:20:37.181568+00:00
-- url     : https://prove2.me/submissions/095ccf9a-498d-417d-9405-57d700b8c9e0

import Mathlib
import Definitions.hex_c3.hex_8d.Def_ApproxNashSet_Model

open scoped Pointwise

open ApproxNashSet
/-! **ε-Pareto optimality for problem (3) is a unilateral ε-best response.**
Feinstein–Hey–Rudloff, arXiv:2310.04176v4, proof of Theorem 3.2, pp.4–5: "by Definition 2.4,
x∗ ∈ ǫ argMin{(x−i, −x−i, fi(x))|x ∈ X} is equivalent to: there does not exists an x ∈ X such that
x−i = x∗−i and fi(x) < fi(x∗) − ǫ. This is equivalent to fi(xi, x∗−i) + ǫ ≥ fi(x∗) for any
xi ∈ Xi such that (xi, x∗−i) ∈ X."

For every player `i`, every real `ε` and every joint strategy `x*`, `x*` is ε-Pareto optimal for
problem (3) with respect to `c̄ᵢ = (0, 0, 1)` iff `x* ∈ X` and
`fᵢ(x*) ≤ fᵢ(xᵢ, x*₋ᵢ) + ε` for every `xᵢ` with `(xᵢ, x*₋ᵢ) ∈ X`.

**Formalization Note.** No assumption on `f` or `X`. Stated for every real `ε` (the paper's
`ε > 0`; `ε = 0` is Pareto optimality). `(xᵢ, x*₋ᵢ)` is `Function.update xs i xi`. -/

/-- An update of player `i` leaves the other players' strategies unchanged:
`minus n i (update xs i xi) = minus n i xs`. -/
lemma minus_update {ι : Type} [DecidableEq ι] {n : ι → ℕ} (i : ι) (xs : Joint n)
    (xi : Fin (n i) → ℝ) :
    minus n i (Function.update xs i xi) = minus n i xs := by
  ext j x
  simp [minus, Function.update, j.2]

namespace P2MHole01_d3a20893
theorem solution {ι : Type} [inst : DecidableEq ι] {n : ι → ℕ} (i : ι) (xs z : Joint n) :
  minus n i z = minus n i xs ↔ z = Function.update xs i (z i) := by
  constructor
  · intro h
    funext j
    by_cases hij : j = i
    · rw [hij]
      exact (Function.update_self i (z i) xs).symm
    · have hupd : Function.update xs i (z i) j = xs j := by
        unfold Function.update
        simp [hij]
      rw [hupd]
      exact congrArg (fun w : OthersStrat n i => w ⟨j, hij⟩) h
  · intro h
    rw [h]
    exact minus_update i xs (z i)
end P2MHole01_d3a20893

/-- Agreeing with `xs` on every `j ≠ i` is exactly being an update of `xs` at `i`. -/
lemma slice_update {ι : Type} [DecidableEq ι] {n : ι → ℕ} (i : ι) (xs z : Joint n) :
    minus n i z = minus n i xs ↔ z = Function.update xs i (z i) := by
  (first | exact P2MHole01_d3a20893.solution i xs z | (apply P2MHole01_d3a20893.solution <;> assumption))

namespace P2MHole02_1258c3b1
/-- The two other-players blocks of a dominating point satisfy `d₁ = -d₂` with
`0 ≤ d₁` and `0 ≤ d₂`, hence both are zero. -/
lemma opp_zero {ι : Type} [DecidableEq ι] {n : ι → ℕ} (i : ι) (d1 d2 : OthersStrat n i)
    (hrel : d1 = -d2) (h01 : 0 ≤ d1) (h02 : 0 ≤ d2) : d1 = 0 ∧ d2 = 0 := by
  refine ⟨?_, ?_⟩
  · ext j k
    apply le_antisymm
    · have hj : d1 j k = -(d2 j k) := by simpa using congrArg (fun t => t j k) hrel
      rw [hj]
      exact neg_nonpos.mpr (h02 j k)
    · exact h01 j k
  · ext j k
    apply le_antisymm
    · have hneg : 0 ≤ -(d2 j k) := by simpa [hrel] using h01 j k
      exact neg_nonneg.mp hneg
    · exact h02 j k

/-- `0 ≤ (0, 0, a)` whenever `0 ≤ a`, for the componentwise order on `Obj`. -/
lemma zero_zero_le {ι : Type} [DecidableEq ι] {n : ι → ℕ} (i : ι) (a : ℝ) (h0a : 0 ≤ a) :
    (0 : Obj n i) ≤ (0, 0, a) := by
  simp only [Prod.le_def, Prod.fst_zero, Prod.snd_zero]
  refine ⟨?_, ?_, ?_⟩
  · exact le_rfl
  · exact le_rfl
  · exact h0a

/-- A tuple `(0, 0, a)` with `a > 0` is not the zero tuple. -/
lemma not_zero_of_d3pos {ι : Type} [DecidableEq ι] {n : ι → ℕ} (i : ι) (a : ℝ) (ha : 0 < a) :
    (0, 0, a) ≠ (0 : Obj n i) := by
  intro h
  have h0 : (0 : Obj n i) = (0, 0, 0) := by rfl
  rw [h0] at h
  simp only [Prod.mk.injEq] at h
  have ha0 : a = 0 := h.2.2
  rw [ha0] at ha
  exact lt_irrefl 0 ha

/-- If the other players' strategies are fixed, the point `(0, 0, fᵢ(xs) - ε - fᵢ(z))`
is a (strict, non-zero) displacement witnessing the equality in the definition. -/
lemma g_eq_of_minus_eq {ι : Type} [DecidableEq ι] {n : ι → ℕ} (f : ι → Joint n → ℝ) (i : ι)
    (ε : ℝ) (z xs : Joint n) (hminus : minus n i z = minus n i xs) :
    g n f i z = g n f i xs - ε • cbar n i - (0, 0, f i xs - ε - f i z) := by
  simp only [g, cbar, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
    Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · exact hminus
  · rw [hminus]
  · linarith

theorem solution {ι : Type} [inst : DecidableEq ι] {n : ι → ℕ} (f : ι → Joint n → ℝ) (i : ι) (ε : ℝ)
  (z xs : Joint n) :
  (∃ (d : Obj n i), (0 : Obj n i) ≤ d ∧ d ≠ (0 : Obj n i) ∧ g n f i z = g n f i xs - ε • cbar n i - d) ↔
    minus n i z = minus n i xs ∧ f i z + ε < f i xs := by
  constructor
  · rintro ⟨d, hd0, hdne, heq⟩
    rcases d with ⟨d1, d2, d3⟩
    simp only [g, cbar, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
      Prod.mk_sub_mk, sub_zero, Prod.mk.injEq] at heq
    rcases heq with ⟨he1, he2, he3⟩
    simp only [Prod.le_def, Prod.fst_zero, Prod.snd_zero] at hd0
    have hd01 : 0 ≤ d1 := hd0.1
    have hd02 : 0 ≤ d2 := hd0.2.1
    have hd03 : 0 ≤ d3 := hd0.2.2
    -- d₁ = -d₂: both equal `minus xs - minus z`
    have hrel : d1 = -d2 := by
      have hA : d1 = minus n i xs - minus n i z := by rw [he1]; abel
      have hB : -d2 = minus n i xs - minus n i z := by rw [sub_eq_add_neg, he2]; abel
      exact hA.trans hB.symm
    have hboth := opp_zero i d1 d2 hrel hd01 hd02
    -- the other players' strategies are unchanged
    have hminus : minus n i z = minus n i xs := by
      ext j k
      rw [he1]
      simp [hrel]
      have h2z : d2 j k = 0 := by
        have hneg : 0 ≤ -(d2 j k) := by simpa [hrel] using hd01 j k
        exact le_antisymm (neg_nonneg.mp hneg) (hd02 j k)
      simp [h2z]
    -- d₃ > 0 (since d ≠ 0), hence f z + ε < f xs
    have hd3pos : 0 < d3 := by
      rcases eq_or_lt_of_le hd03 with hd3z | hd3lt
      · have hz : (d1, d2, d3) = (0, 0, 0) := by simp [hboth.1, hboth.2, hd3z]
        rw [hz] at hdne
        exact absurd rfl hdne
      · exact hd3lt
    exact ⟨hminus, by rw [he3, sub_sub, sub_eq_add_neg]; linarith⟩
  · rintro ⟨hminus, hlt⟩
    have h0d3 : 0 ≤ f i xs - ε - f i z := by
      rw [sub_sub, sub_nonneg, add_comm]
      exact le_of_lt hlt
    have hd3pos : 0 < f i xs - ε - f i z := by
      rw [sub_sub, sub_pos, add_comm]
      exact hlt
    refine ⟨(0, 0, f i xs - ε - f i z), ?_, ?_, ?_⟩
    · exact zero_zero_le i (f i xs - ε - f i z) h0d3
    · exact not_zero_of_d3pos i (f i xs - ε - f i z) hd3pos
    · exact g_eq_of_minus_eq f i ε z xs hminus
end P2MHole02_1258c3b1

/-- A point `z` can equal `g(xs) − ε•c̄ᵢ − d` for some nonzero nonnegative `d` iff it keeps the
other players' strategies fixed (`minus z i = minus xs i`) and strictly improves:
`f i z + ε < f i xs`. The two other-players components force `d₁ = d₂ = 0`. -/
-- riskiest
lemma dom_iff {ι : Type} [DecidableEq ι] {n : ι → ℕ} (f : ι → Joint n → ℝ) (i : ι) (ε : ℝ)
    (z xs : Joint n) :
    (∃ (d : Obj n i), 0 ≤ d ∧ d ≠ 0 ∧ g n f i z = g n f i xs - ε • cbar n i - d) ↔
      minus n i z = minus n i xs ∧ f i z + ε < f i xs := by
  (first | exact P2MHole02_1258c3b1.solution f i ε z xs | (apply P2MHole02_1258c3b1.solution <;> assumption))

namespace P2MHole03_ae34f688
theorem solution {D Z : Type} [inst : AddCommGroup Z] [inst_1 : Module ℝ Z] [inst_2 : PartialOrder Z]
  (g : D → Z) (S : Set D) (c : Z) (ε : ℝ) (xs : D) :
  xs ∈ epsArgMin g S c ε ↔
    xs ∈ S ∧ ¬∃ (z : D) (d : Z), z ∈ S ∧ (0 : Z) ≤ d ∧ d ≠ (0 : Z) ∧ g z = g xs - ε • c - d := by
  simp only [epsArgMin, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hS, hEmpty⟩
    constructor
    · exact hS
    · rw [Set.eq_empty_iff_forall_notMem] at hEmpty
      rintro ⟨z, d, hdz, hd0, hdne, hge⟩
      exact hEmpty (g z)
        ⟨⟨d, ⟨hd0, hdne⟩, by rw [hge]⟩, ⟨z, hdz, rfl⟩⟩
  · rintro ⟨hS, hNotE⟩
    constructor
    · exact hS
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨⟨d, ⟨hd0, hdne⟩, hdy⟩, ⟨z, hdz, hyz⟩⟩
      apply hNotE
      refine ⟨z, d, hdz, hd0, hdne, ?_⟩
      exact hyz.trans hdy.symm
end P2MHole03_ae34f688

/-- Unfolding Definition 2.4: membership in `epsArgMin` is `xs ∈ S` and no `z ∈ S` satisfies
`g z = g xs − ε • c − d` for a nonzero nonnegative `d` (the image intersection is pointwise). -/
lemma epsMin_unfold {D Z : Type} [AddCommGroup Z] [Module ℝ Z] [PartialOrder Z] (g : D → Z)
    (S : Set D) (c : Z) (ε : ℝ) (xs : D) :
    xs ∈ epsArgMin g S c ε ↔
      xs ∈ S ∧ ¬ ∃ (z : D) (d : Z), z ∈ S ∧ 0 ≤ d ∧ d ≠ 0 ∧ g z = g xs - ε • c - d := by
  (first | exact P2MHole03_ae34f688.solution g S c ε xs | (apply P2MHole03_ae34f688.solution <;> assumption))

/-- **ε-Pareto optimality for problem (3) is a unilateral ε-best response.**
Feinstein–Hey–Rudloff, arXiv:2310.04176v4, proof of Theorem 3.2, pp.4–5: "by Definition 2.4,
x∗ ∈ ǫ argMin{(x−i, −x−i, fi(x))|x ∈ X} is equivalent to: there does not exists an x ∈ X such that
x−i = x∗−i and fi(x) < fi(x∗) − ǫ. This is equivalent to fi(xi, x∗−i) + ǫ ≥ fi(x∗) for any
xi ∈ Xi such that (xi, x∗−i) ∈ X."

For every player `i`, every real `ε` and every joint strategy `x*`, `x*` is ε-Pareto optimal for
problem (3) with respect to `c̄ᵢ = (0, 0, 1)` iff `x* ∈ X` and
`fᵢ(x*) ≤ fᵢ(xᵢ, x*₋ᵢ) + ε` for every `xᵢ` with `(xᵢ, x*₋ᵢ) ∈ X`.

**Formalization Note.** No assumption on `f` or `X`. Stated for every real `ε` (the paper's
`ε > 0`; `ε = 0` is Pareto optimality). `(xᵢ, x*₋ᵢ)` is `Function.update xs i xi`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (X : Set (Joint n)) (i : ι) (ε : ℝ) (xs : Joint n) :
    xs ∈ epsArgMin (g n f i) X (cbar n i) ε ↔
      xs ∈ X ∧ ∀ xi : Fin (n i) → ℝ, Function.update xs i xi ∈ X →
        f i xs ≤ f i (Function.update xs i xi) + ε := by
  simp only [epsMin_unfold]
  constructor
  · rintro ⟨hX, hne⟩
    refine ⟨hX, ?_⟩
    intro xi hxi
    by_contra h
    have hlt : f i (Function.update xs i xi) + ε < f i xs := not_le.mp h
    obtain ⟨d, hd0, hdne, heq⟩ :=
      (dom_iff f i ε (Function.update xs i xi) xs).mpr ⟨minus_update i xs xi, hlt⟩
    exact hne ⟨Function.update xs i xi, d, hxi, hd0, hdne, heq⟩
  · rintro ⟨hX, hb⟩
    constructor
    · exact hX
    · intro hdom
      obtain ⟨z, d, hzX, hd0, hdne, heq⟩ := hdom
      obtain ⟨hslice, hstrict⟩ := (dom_iff f i ε z xs).mp ⟨d, hd0, hdne, heq⟩
      have hzl : z = Function.update xs i (z i) := (slice_update i xs z).mp hslice
      have hbest := hb (z i) (by simpa [hzl.symm] using hzX)
      have hstrict' : f i (Function.update xs i (z i)) + ε < f i xs :=
        by simpa [hzl.symm] using hstrict
      linarith
