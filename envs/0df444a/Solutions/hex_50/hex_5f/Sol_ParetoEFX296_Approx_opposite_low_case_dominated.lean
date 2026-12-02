-- Prove2me | solution 1 for ParetoEFX296.Approx.opposite_low_case_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:16.866443+00:00
-- url     : https://prove2.me/submissions/16af9ff7-6e77-4ea2-b026-1efdda410545

import Definitions.hex_bf.hex_f2.Def_ParetoEFX296_Approx_Instance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

-- P034Base.lean
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ParetoEFX296.Approx.P034
open ParetoEFX296.Approx

def slope : Agent → Good → Nat
  | .one, .x => 3 | .one, .y => 2
  | .one, .a | .one, .b | .one, .e => 1
  | .two, .x => 2 | .two, .y => 3
  | .two, .b | .two, .c | .two, .e => 1
  | .three, .x => 3 | .three, .y => 2
  | .three, .c | .three, .d | .three, .e => 1
  | .four, .x => 2 | .four, .y => 3
  | .four, .a | .four, .d | .four, .e => 1
  | _, _ => 0

def constant : Agent → Good → Nat
  | .one, .y | .one, .p => 2
  | .one, .c | .one, .d | .one, .q => 1
  | .two, .x | .two, .q => 2
  | .two, .a | .two, .d | .two, .p => 1
  | .three, .y | .three, .p => 2
  | .three, .a | .three, .b | .three, .q => 1
  | .four, .x | .four, .q => 2
  | .four, .b | .four, .c | .four, .p => 1
  | _, _ => 0

def base (i : Agent) (g : Good) : Nat := 6 * slope i g + constant i g

def coeffValue (v : Agent → Good → Nat) (A : Allocation Agent Good)
    (i j : Agent) : Nat :=
  (if A .x = j then v i .x else 0) +
  (if A .y = j then v i .y else 0) +
  (if A .a = j then v i .a else 0) +
  (if A .b = j then v i .b else 0) +
  (if A .c = j then v i .c else 0) +
  (if A .d = j then v i .d else 0) +
  (if A .e = j then v i .e else 0) +
  (if A .p = j then v i .p else 0) +
  (if A .q = j then v i .q else 0)

def obstruct (A : Allocation Agent Good) (i : Agent) (g : Good) : Bool :=
  let j := A g
  let a := coeffValue slope A i i
  let b := coeffValue base A i i
  let c := coeffValue slope A i j - slope i g
  let d := coeffValue base A i j - base i g
  decide (i ≠ j ∧ 0 < d ∧ 3*a ≤ 2*c ∧ 3*b+18*a ≤ 2*d+15*c ∧ 18*b ≤ 15*d)

def agents : List Agent := [.one,.two,.three,.four]
def goods : List Good := [.x,.y,.a,.b,.c,.d,.e,.p,.q]

def obstructed (A : Allocation Agent Good) : Bool :=
  agents.any fun i => goods.any fun g => obstruct A i g

def alloc (x y a b c d e p q : Agent) : Allocation Agent Good
  | .x => x | .y => y | .a => a | .b => b | .c => c | .d => d
  | .e => e | .p => p | .q => q

def dominators : List (Allocation Agent Good) := [
  alloc .one .three .four .two .two .four .two .three .four,
  alloc .one .three .four .two .two .four .four .three .two,
  alloc .four .two .one .one .three .three .one .three .four,
  alloc .four .two .one .one .three .three .three .one .four,
  alloc .three .one .four .two .two .four .two .one .four,
  alloc .three .one .four .two .two .four .four .one .two,
  alloc .two .four .one .one .three .three .one .three .two,
  alloc .two .four .one .one .three .three .three .one .two,
  alloc .one .two .four .two .three .four .three .three .four,
  alloc .one .four .four .two .two .three .three .three .two,
  alloc .one .two .four .one .three .three .four .three .four,
  alloc .three .two .one .one .three .four .four .one .four,
  alloc .three .two .four .one .two .four .one .one .four,
  alloc .three .four .one .two .two .four .one .one .two,
  alloc .one .four .one .two .three .three .two .three .two,
  alloc .three .four .one .one .two .three .two .one .two
]

def dominates (A B : Allocation Agent Good) : Bool :=
  (agents.all fun i => decide (coeffValue slope A i i ≤ coeffValue slope B i i ∧
    coeffValue base A i i ≤ coeffValue base B i i)) &&
  (agents.any fun i => decide (coeffValue base A i i < coeffValue base B i i))

def covered (A : Allocation Agent Good) : Bool :=
  obstructed A || dominators.any (dominates A)


end ParetoEFX296.Approx.P034

-- P034Bridge.lean
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ParetoEFX296.Approx.P034
open ParetoEFX296.Approx

lemma coefficient_identity (K : ℕ) (i : Agent) (g : Good) :
    inst K i g = (slope i g : ℝ) * ((K : ℝ) - 6) + (base i g : ℝ) := by
  cases i <;> cases g <;> norm_num [inst, slope, base, constant] <;> ring

lemma coeffValue_eq_sum (v : Agent → Good → Nat) (A : Allocation Agent Good)
    (i j : Agent) : coeffValue v A i j = ∑ g ∈ bundle A j, v i g := by
  have h : (Finset.univ : Finset Good) = {.x,.y,.a,.b,.c,.d,.e,.p,.q} := rfl
  simp [bundle, Finset.sum_filter, h, coeffValue, add_assoc]

lemma value_identity (K : ℕ) (A : Allocation Agent Good) (i j : Agent) :
    value (inst K) i (bundle A j) =
    (coeffValue slope A i j : ℝ) * ((K : ℝ) - 6) + (coeffValue base A i j : ℝ) := by
  simp only [value, coefficient_identity, Finset.sum_add_distrib,
    ← Finset.sum_mul, coeffValue_eq_sum, Nat.cast_sum]

lemma coeffValue_ge_entry (v : Agent → Good → Nat) (A : Allocation Agent Good)
    (i : Agent) (g : Good) : v i g ≤ coeffValue v A i (A g) := by
  rw [coeffValue_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [bundle])

lemma erased_value_identity (K : ℕ) (A : Allocation Agent Good) (i : Agent) (g : Good) :
    value (inst K) i ((bundle A (A g)).erase g) =
    ((coeffValue slope A i (A g) - slope i g : Nat) : ℝ) * ((K : ℝ) - 6) +
      ((coeffValue base A i (A g) - base i g : Nat) : ℝ) := by
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have hsum : value (inst K) i ((bundle A (A g)).erase g) + inst K i g =
      value (inst K) i (bundle A (A g)) := by
    exact Finset.sum_erase_add _ _ hg
  rw [value_identity, coefficient_identity] at hsum
  rw [Nat.cast_sub (coeffValue_ge_entry slope A i g),
    Nat.cast_sub (coeffValue_ge_entry base A i g)]
  linarith

lemma obstruction_algebra (K a b c d : Nat) (hK : 6 ≤ K)
    (hd : 0 < d) (h₂ : 3*a ≤ 2*c)
    (h₁ : 3*b + 18*a ≤ 2*d + 15*c) (h₀ : 18*b ≤ 15*d)
    (α : ℝ) (hα : (2 : ℝ)/3 + 1/(K:ℝ) < α) :
    (a:ℝ)*((K:ℝ)-6)+(b:ℝ) < α*((c:ℝ)*((K:ℝ)-6)+(d:ℝ)) := by
  have hKr : (6:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have ht : (0:ℝ) ≤ (K:ℝ)-6 := by linarith
  have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have h₂r : (3:ℝ)*a ≤ 2*c := by exact_mod_cast h₂
  have h₁r : (3:ℝ)*b+18*a ≤ 2*d+15*c := by exact_mod_cast h₁
  have h₀r : (18:ℝ)*b ≤ 15*d := by exact_mod_cast h₀
  have hprod₂ := mul_nonneg (sub_nonneg.mpr h₂r) (sq_nonneg ((K:ℝ)-6))
  have hprod₁ := mul_nonneg (sub_nonneg.mpr h₁r) ht
  have hpoly : (3:ℝ)*K*((a:ℝ)*((K:ℝ)-6)+(b:ℝ)) ≤
      (2*(K:ℝ)+3)*((c:ℝ)*((K:ℝ)-6)+(d:ℝ)) := by
    nlinarith
  have hwpos : (0:ℝ) < (c:ℝ)*((K:ℝ)-6)+(d:ℝ) := by positivity
  have hx : (1:ℝ)/(K:ℝ) < α-2/3 := by linarith
  have hx' := (div_lt_iff₀ hKpos).mp hx
  have halpha : 2*(K:ℝ)+3 < 3*(K:ℝ)*α := by nlinarith
  have hm := mul_lt_mul_of_pos_right halpha hwpos
  nlinarith

lemma obstruct_sound (K : Nat) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2:ℝ)/3+1/(K:ℝ)<α) (A : Allocation Agent Good) (i : Agent) (g : Good)
    (h : obstruct A i g = true) : ¬ IsAlphaEFX (inst K) α A := by
  simp only [obstruct, decide_eq_true_eq] at h
  intro hefx
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have hle := hefx i (A g) h.1 g hg
  rw [erased_value_identity, value_identity] at hle
  exact (not_lt_of_ge hle) (obstruction_algebra K _ _ _ _ hK h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2 α hα)

lemma dominates_sound (K : Nat) (hK : 6 ≤ K) (A B : Allocation Agent Good)
    (h : dominates A B = true) : ParetoDominates (inst K) B A := by
  have hKr : (6:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have ht : (0:ℝ) ≤ (K:ℝ)-6 := by linarith
  simp only [dominates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  have hi (i : Agent) : i ∈ agents := by cases i <;> simp [agents]
  constructor
  · intro i
    have hle := h.1 i (hi i)
    rw [value_identity, value_identity]
    have hs : (coeffValue slope A i i : ℝ) ≤ coeffValue slope B i i :=
      by exact_mod_cast hle.1
    have hb : (coeffValue base A i i : ℝ) ≤ coeffValue base B i i :=
      by exact_mod_cast hle.2
    exact add_le_add (mul_le_mul_of_nonneg_right hs ht) hb
  · obtain ⟨i, _, hlt⟩ := h.2
    refine ⟨i, ?_⟩
    rw [value_identity, value_identity]
    have hs : (coeffValue slope A i i : ℝ) ≤ coeffValue slope B i i :=
      by exact_mod_cast (h.1 i (hi i)).1
    have hb : (coeffValue base A i i : ℝ) < coeffValue base B i i :=
      by exact_mod_cast hlt
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hs ht) hb

lemma covered_sound (K : Nat) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (h : covered A = true) :
    ¬ (IsAlphaEFX (inst K) α A ∧ IsParetoOptimal (inst K) A) := by
  intro ⟨hefx, hpareto⟩
  simp only [covered, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [obstructed, List.any_eq_true] at h
    obtain ⟨i, _, g, _, hg⟩ := h
    exact obstruct_sound K hK α hα A i g hg hefx
  · simp only [List.any_eq_true] at h
    obtain ⟨B, _, hB⟩ := h
    exact hpareto ⟨B, dominates_sound K hK A B hB⟩

end ParetoEFX296.Approx.P034

namespace ParetoEFX296.Approx.P034

def pick (i j : Agent) (b : Bool) : Agent := if b then i else j

def adjacentAlloc (a b c d e p q : Bool) : Allocation Agent Good :=
  alloc .one .two (pick .three .four a) (pick .three .four b)
    (pick .three .four c) (pick .three .four d) (pick .three .four e)
    (pick .three .four p) (pick .three .four q)

def oppositeAlloc (a b c d p q : Bool) : Allocation Agent Good :=
  alloc .one .three (pick .two .four a) (pick .two .four b)
    (pick .two .four c) (pick .two .four d) .two
    (pick .two .four p) (pick .two .four q)

lemma singleton_owner (A : Allocation Agent Good) (i : Agent) (g : Good)
    (h : bundle A i = {g}) : A g = i := by
  have hg : g ∈ bundle A i := by rw [h]; simp
  simpa [bundle] using hg

lemma singleton_nonowner (A : Allocation Agent Good) (i : Agent) (g : Good)
    (h : bundle A i = {g}) (k : Good) (hk : k ≠ g) : A k ≠ i := by
  intro hi
  have hm : k ∈ bundle A i := by simp [bundle, hi]
  rw [h] at hm
  exact hk (Finset.mem_singleton.mp hm)

lemma adjacent_repr (A : Allocation Agent Good)
    (hx : bundle A .one = {Good.x}) (hy : bundle A .two = {Good.y}) :
    A = adjacentAlloc (decide (A .a = .three)) (decide (A .b = .three))
      (decide (A .c = .three)) (decide (A .d = .three)) (decide (A .e = .three))
      (decide (A .p = .three)) (decide (A .q = .three)) := by
  have hh (g : Good) (hgx : g ≠ .x) (hgy : g ≠ .y) :
      A g = pick .three .four (decide (A g = .three)) := by
    have h1 := singleton_nonowner A .one .x hx g hgx
    have h2 := singleton_nonowner A .two .y hy g hgy
    cases hi : A g <;> simp_all [pick]
  funext g
  cases g with
  | x => simpa [adjacentAlloc, alloc] using singleton_owner A .one .x hx
  | y => simpa [adjacentAlloc, alloc] using singleton_owner A .two .y hy
  | a => simpa [adjacentAlloc, alloc] using hh .a (by decide) (by decide)
  | b => simpa [adjacentAlloc, alloc] using hh .b (by decide) (by decide)
  | c => simpa [adjacentAlloc, alloc] using hh .c (by decide) (by decide)
  | d => simpa [adjacentAlloc, alloc] using hh .d (by decide) (by decide)
  | e => simpa [adjacentAlloc, alloc] using hh .e (by decide) (by decide)
  | p => simpa [adjacentAlloc, alloc] using hh .p (by decide) (by decide)
  | q => simpa [adjacentAlloc, alloc] using hh .q (by decide) (by decide)

lemma opposite_repr (A : Allocation Agent Good)
    (hx : bundle A .one = {Good.x}) (hy : bundle A .three = {Good.y})
    (he : A .e = Agent.two) :
    A = oppositeAlloc (decide (A .a = .two)) (decide (A .b = .two))
      (decide (A .c = .two)) (decide (A .d = .two))
      (decide (A .p = .two)) (decide (A .q = .two)) := by
  have hh (g : Good) (hgx : g ≠ .x) (hgy : g ≠ .y) :
      A g = pick .two .four (decide (A g = .two)) := by
    have h1 := singleton_nonowner A .one .x hx g hgx
    have h3 := singleton_nonowner A .three .y hy g hgy
    cases hi : A g <;> simp_all [pick]
  funext g
  cases g with
  | x => simpa [oppositeAlloc, alloc] using singleton_owner A .one .x hx
  | y => simpa [oppositeAlloc, alloc] using singleton_owner A .three .y hy
  | a => simpa [oppositeAlloc, alloc] using hh .a (by decide) (by decide)
  | b => simpa [oppositeAlloc, alloc] using hh .b (by decide) (by decide)
  | c => simpa [oppositeAlloc, alloc] using hh .c (by decide) (by decide)
  | d => simpa [oppositeAlloc, alloc] using hh .d (by decide) (by decide)
  | e => simpa [oppositeAlloc, alloc] using he
  | p => simpa [oppositeAlloc, alloc] using hh .p (by decide) (by decide)
  | q => simpa [oppositeAlloc, alloc] using hh .q (by decide) (by decide)

def cs (A : Allocation Agent Good) (i : Agent) : ℕ := coeffValue slope A i i
def cb (A : Allocation Agent Good) (i : Agent) : ℕ := coeffValue base A i i

def AdjNumbers (A : Allocation Agent Good) : Prop :=
  (cs A .three ≤ cs A .four ∧ cb A .three < cb A .four) ∨
  (cs A .three ≤ 2 ∧ cb A .three ≤ 16 ∧ cs A .four ≤ 2 ∧ cb A .four ≤ 14 ∧
    cs A .three + cs A .four ≤ 4 ∧ cb A .three + cb A .four ≤ 29)

instance (A : Allocation Agent Good) : Decidable (AdjNumbers A) := by
  unfold AdjNumbers; infer_instance

def OppNumbers (A : Allocation Agent Good) : Prop :=
  cs A .two + cs A .four ≤ 5 ∧ cb A .two + cb A .four ≤ 33 ∧
  cs A .four ≤ 2 ∧ cb A .four ≤ 16 ∧
  ((cs A .two ≤ 3 ∧ cb A .two < 19) ∨
    (cs A .four ≤ 2 ∧ cb A .four ≤ 14 ∧ cs A .two ≤ 3 ∧ cb A .two ≤ 23))

instance (A : Allocation Agent Good) : Decidable (OppNumbers A) := by
  unfold OppNumbers; infer_instance

/-- Exhaustion of 128 adjacent-owner assignments, checked by the Lean kernel. -/
theorem adjacent_certificate : ∀ a b c d e p q : Bool,
    (obstructed (adjacentAlloc a b c d e p q) ||
      decide (AdjNumbers (adjacentAlloc a b c d e p q))) = true := by
  decide +kernel

/-- Exhaustion of 64 opposite-owner assignments, checked by the Lean kernel. -/
theorem opposite_certificate : ∀ a b c d p q : Bool,
    (obstructed (oppositeAlloc a b c d p q) ||
      decide (OppNumbers (oppositeAlloc a b c d p q))) = true := by
  decide +kernel

lemma obstructed_sound (K : ℕ) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (h : obstructed A = true) :
    ¬ IsAlphaEFX (inst K) α A := by
  simp only [obstructed, List.any_eq_true] at h
  obtain ⟨i, _, g, _, hg⟩ := h
  exact obstruct_sound K hK α hα A i g hg

lemma affine_le_nat (z : ℝ) (hz : 0 ≤ z) (a b c d : ℕ)
    (hac : a ≤ c) (hbd : b ≤ d) :
    (a : ℝ) * z + b ≤ (c : ℝ) * z + d := by
  have ha : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hb : (b : ℝ) ≤ d := by exact_mod_cast hbd
  exact add_le_add (mul_le_mul_of_nonneg_right ha hz) hb

lemma affine_lt_nat (z : ℝ) (hz : 0 ≤ z) (a b c d : ℕ)
    (hac : a ≤ c) (hbd : b < d) :
    (a : ℝ) * z + b < (c : ℝ) * z + d := by
  have ha : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hb : (b : ℝ) < d := by exact_mod_cast hbd
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right ha hz) hb

lemma utility_affine (K : ℕ) (A : Allocation Agent Good) (i : Agent) :
    utility K A i = (cs A i : ℝ) * ((K : ℝ) - 6) + cb A i :=
  value_identity K A i i

lemma adjacent_bounds (K : ℕ) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (hEFX : IsAlphaEFX (inst K) α A)
    (hx : bundle A .one = {Good.x}) (hy : bundle A .two = {Good.y})
    (s t : ℝ) (hu : utility K A = profile (3 * (K : ℝ)) (3 * (K : ℝ)) s t)
    (hst : t ≤ s) :
    s ≤ 2 * (K : ℝ) + 4 ∧ t ≤ 2 * (K : ℝ) + 2 ∧
      s + t ≤ 4 * (K : ℝ) + 5 := by
  have hA := adjacent_repr A hx hy
  have hc := adjacent_certificate (decide (A .a = .three)) (decide (A .b = .three))
    (decide (A .c = .three)) (decide (A .d = .three)) (decide (A .e = .three))
    (decide (A .p = .three)) (decide (A .q = .three))
  rw [← hA] at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ho | hn
  · exact (obstructed_sound K hK α hα A ho hEFX).elim
  have hz : (0 : ℝ) ≤ (K : ℝ) - 6 := by
    have hKr : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hsaff := utility_affine K A .three
  have htaff := utility_affine K A .four
  rw [hu] at hsaff htaff
  simp only [profile] at hsaff htaff
  rcases hn with hord | hn
  · have hh := affine_lt_nat ((K : ℝ) - 6) hz _ _ _ _ hord.1 hord.2
    exfalso
    linarith
  rcases hn with ⟨hs1, hs0, ht1, ht0, hsum1, hsum0⟩
  have hs' := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ hs1 hs0
  have ht' := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ ht1 ht0
  have hsum := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ hsum1 hsum0
  push_cast at hs' ht' hsum
  constructor
  · linarith
  constructor <;> nlinarith

lemma opposite_bounds (K : ℕ) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (hEFX : IsAlphaEFX (inst K) α A)
    (hx : bundle A .one = {Good.x}) (hy : bundle A .three = {Good.y})
    (he : A .e = Agent.two) (s t : ℝ)
    (hu : utility K A = profile (3 * (K : ℝ)) s (2 * (K : ℝ) + 2) t) :
    s + t ≤ 5 * (K : ℝ) + 3 ∧ t ≤ 2 * (K : ℝ) + 4 ∧
    (3 * (K : ℝ) + 1 ≤ s → t ≤ 2 * (K : ℝ) + 2 ∧ s ≤ 3 * (K : ℝ) + 5) := by
  have hA := opposite_repr A hx hy he
  have hc := opposite_certificate (decide (A .a = .two)) (decide (A .b = .two))
    (decide (A .c = .two)) (decide (A .d = .two))
    (decide (A .p = .two)) (decide (A .q = .two))
  rw [← hA] at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ho | hn
  · exact (obstructed_sound K hK α hα A ho hEFX).elim
  have hz : (0 : ℝ) ≤ (K : ℝ) - 6 := by
    have hKr : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hsaff := utility_affine K A .two
  have htaff := utility_affine K A .four
  rw [hu] at hsaff htaff
  simp only [profile] at hsaff htaff
  rcases hn with ⟨hsum1, hsum0, ht1, ht0, hhigh⟩
  have hsum := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ hsum1 hsum0
  have ht' := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ ht1 ht0
  push_cast at hsum ht'
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · linarith
  intro hs
  rcases hhigh with hsmall | ⟨ht1', ht0', hs1', hs0'⟩
  · have hh := affine_lt_nat ((K : ℝ) - 6) hz _ _ _ _ hsmall.1 hsmall.2
    push_cast at hh
    exfalso
    linarith
  · have ht'' := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ ht1' ht0'
    have hs'' := affine_le_nat ((K : ℝ) - 6) hz _ _ _ _ hs1' hs0'
    push_cast at ht'' hs''
    constructor <;> linarith

lemma utility_B₁ (K : ℕ) :
    utility K B₁ = profile (3 * (K : ℝ)) (3 * (K : ℝ))
      (2 * (K : ℝ) + 4) (2 * (K : ℝ) + 2) := by
  have hU : (Finset.univ : Finset Good) = {.x,.y,.a,.b,.c,.d,.e,.p,.q} := rfl
  funext i
  cases i <;> simp [utility, value, bundle, Finset.sum_filter, B₁, inst, profile, hU] <;> ring

lemma utility_B₂ (K : ℕ) :
    utility K B₂ = profile (3 * (K : ℝ)) (3 * (K : ℝ))
      (2 * (K : ℝ) + 2) (2 * (K : ℝ) + 4) := by
  have hU : (Finset.univ : Finset Good) = {.x,.y,.a,.b,.c,.d,.e,.p,.q} := rfl
  funext i
  cases i <;> simp [utility, value, bundle, Finset.sum_filter, B₂, inst, profile, hU] <;> ring

lemma utility_C (K : ℕ) :
    utility K C = profile (3 * (K : ℝ)) (4 * (K : ℝ))
      (2 * (K : ℝ) + 2) (2 * (K : ℝ) + 2) := by
  have hU : (Finset.univ : Finset Good) = {.x,.y,.a,.b,.c,.d,.e,.p,.q} := rfl
  funext i
  cases i <;> simp [utility, value, bundle, Finset.sum_filter, C, inst, profile, hU] <;> ring

lemma sum_profile (a b c d : ℝ) :
    (∑ i : Agent, profile a b c d i) = a + b + c + d := by
  have hU : (Finset.univ : Finset Agent) = {.one,.two,.three,.four} := rfl
  simp [hU, profile] <;> ring

end ParetoEFX296.Approx.P034


open ParetoEFX296.Approx

theorem solution (K : ℕ) (hK : 6 ≤ K) (α : ℝ) (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (hEFX : IsAlphaEFX (inst K) α A)
    (hx : bundle A .one = {Good.x}) (hy : bundle A .three = {Good.y})
    (he : A .e = Agent.two) (s t : ℝ)
    (hu : utility K A = profile (3 * (K : ℝ)) s (2 * (K : ℝ) + 2) t) :
    s + t ≤ 5 * (K : ℝ) + 3 ∧ t ≤ 2 * (K : ℝ) + 4 ∧
    (s ≤ 3 * (K : ℝ) →
      utility K B₂ = profile (3 * (K : ℝ)) (3 * (K : ℝ))
        (2 * (K : ℝ) + 2) (2 * (K : ℝ) + 4) ∧
      ParetoDominates (inst K) B₂ A ∧
      (∑ i : Agent, utility K A i) + 1 ≤ ∑ i : Agent, utility K B₂ i) := by
  obtain ⟨hsum, ht, _⟩ := P034.opposite_bounds K hK α hα A hEFX hx hy he s t hu
  refine ⟨hsum, ht, ?_⟩
  intro hs
  have hB := P034.utility_B₂ K
  refine ⟨hB, ?_, ?_⟩
  · constructor
    · intro i
      change utility K A i ≤ utility K B₂ i
      rw [hu, hB]
      cases i with
      | one => exact le_rfl
      | two => exact hs
      | three => exact le_rfl
      | four => exact ht
    · by_cases hlt : s < 3 * (K : ℝ)
      · refine ⟨Agent.two, ?_⟩
        change utility K A .two < utility K B₂ .two
        rw [hu, hB]
        exact hlt
      · refine ⟨Agent.four, ?_⟩
        change utility K A .four < utility K B₂ .four
        rw [hu, hB]
        change t < 2 * (K : ℝ) + 4
        linarith
  · rw [hu, hB, P034.sum_profile, P034.sum_profile]
    linarith

#print axioms solution
