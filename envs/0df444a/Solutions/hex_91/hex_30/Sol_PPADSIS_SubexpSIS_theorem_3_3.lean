-- Prove2me | solution 1 for PPADSIS.SubexpSIS.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-12-01T01:25:46.876931+00:00
-- url     : https://prove2.me/submissions/5f9f7c17-87b9-4427-a3b5-cf0362e057a2

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_9f.hex_65.Def_PPADSIS_SubexpSIS_RSVL
import Theorems.hex_5d.hex_61.Thm_PPADSIS_SubexpSIS_Compile_uniform_circuits
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_f1.hex_55.Def_PPADSIS_SubexpSIS_KarpReduction

/-! ## Part: PolyHelpers -/
section
namespace PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Classical

/-! ### `Poly` helpers -/

section PolyUtil
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem take_poly : Poly (fun x : List Bool × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake encodeBool false⟩
theorem bits_poly : Poly (Nat.bits : ℕ → List Bool) := ⟨PolyProgram.natAsList⟩

theorem app_c [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)
theorem add_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem sub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
theorem mul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 / x.2) ⟨PolyProgram.natDiv⟩ (Poly.pair hf hg)
theorem mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x % g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 % x.2) ⟨PolyProgram.natMod⟩ (Poly.pair hf hg)
theorem len_c [Inhabited β] {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).length) :=
  Poly.comp Poly.list_length hf
theorem range_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.range (f x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := f) Poly.list_indices hf
theorem const_c (b : β) : Poly (fun _ : α => b) := Automatic.Poly.const b
theorem getD_c [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) : Poly (fun x => l.getD (f x) d) := by
  have : (fun x => l.getD (f x) d) = fun x => l[f x]?.getD d := by funext x; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp d (const_c l) hf

theorem encNat_poly : Poly encNat := by
  unfold encNat
  refine app_c ?_ (const_c _)
  exact Poly.list_flatMap (f := fun (_ : ℕ) (b : Bool) => [true, b]) (as := Nat.bits)
    (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (true, [p.2]))
      Poly.list_cons (Poly.pair (const_c true)
      (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (p.2, []))
        Poly.list_cons (Poly.pair Poly.snd (const_c []))))) bits_poly
theorem encNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => encNat (f x)) := Poly.comp encNat_poly hf

theorem pow_c (k : ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const_c 1
  | succ k ih => simpa [pow_succ] using mul_c ih hf

/-- A fixed polynomial is polynomial-time. -/
theorem peval_c (p : Polynomial ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => p.eval (f x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using add_c hp hq
  | monomial k a => simpa [Polynomial.eval_monomial] using mul_c (const_c a) (pow_c k hf)

/-- Unary lists: `replicate` of a polynomial in the length of a list. -/
theorem rep_len_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (f x).length ()) := by
  have : (fun x => List.replicate (f x).length ()) = fun x => (f x).map (fun _ => ()) := by
    funext x; simp [List.map_const']
  rw [this]
  exact Poly.list_map (f := fun (_ : α) (_ : β) => ()) (as := f) (const_c ()) hf

theorem unit_list_eq (l : List Unit) : l = List.replicate l.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

theorem rep_mul (a b : ℕ) :
    List.replicate (a * b) () = (List.replicate a ()).flatMap (fun _ => List.replicate b ()) := by
  rw [unit_list_eq ((List.replicate a ()).flatMap (fun _ => List.replicate b ()))]
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

theorem rep_peval_c [Inhabited β] (p : Polynomial ℕ) {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (p.eval (f x).length) ()) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (fun x => List.replicate ((p + q).eval (f x).length) ()) =
        fun x => List.replicate (p.eval (f x).length) () ++ List.replicate (q.eval (f x).length) () := by
      funext x; rw [Polynomial.eval_add, List.replicate_add]
    rw [e]; exact app_c hp hq
  | monomial k a =>
    have hlen : Poly (fun p : α × Unit => List.replicate (f p.1).length ()) :=
      Poly.comp (f := fun x => List.replicate (f x).length ()) (g := Prod.fst) (rep_len_c hf) Poly.fst
    have hpow : Poly (fun x => List.replicate ((f x).length ^ k) ()) := by
      induction k with
      | zero => simpa using const_c [()]
      | succ k ih =>
        have e : (fun x => List.replicate ((f x).length ^ (k + 1)) ()) =
            fun x => (List.replicate ((f x).length ^ k) ()).flatMap (fun _ => List.replicate (f x).length ()) := by
          funext x; rw [pow_succ, rep_mul]
        rw [e]
        exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate (f x).length ())
          (as := fun x => List.replicate ((f x).length ^ k) ()) hlen ih
    have e : (fun x => List.replicate ((Polynomial.monomial k a).eval (f x).length) ()) =
        fun x => (List.replicate a ()).flatMap (fun _ => List.replicate ((f x).length ^ k) ()) := by
      funext x; rw [Polynomial.eval_monomial, rep_mul]
    rw [e]
    exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate ((f x).length ^ k) ())
      (as := fun _ => List.replicate a ())
      (Poly.comp (f := fun x => List.replicate ((f x).length ^ k) ()) (g := Prod.fst) hpow Poly.fst) (const_c _)

end PolyUtil

attribute [fun_prop] add_c sub_c mul_c div_c mod_c len_c encNat_c const_c app_c

section T
variable {α : Type} [Coding α]

@[fun_prop] theorem and_c {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have : (fun x => decide (p x ∧ q x)) = fun x => (decide (p x) && decide (q x)) := by funext x; simp
  rw [this]; exact Poly.comp Poly.bool_and (Poly.pair hp hq)


end T


section More
variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem cons_c {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) :=
  Poly.comp (f := fun x : β × List β => x.1 :: x.2) (g := fun x => (f x, g x)) Poly.list_cons (Poly.pair hf hg)
@[fun_prop] theorem nil_c : Poly (fun _ : α => ([] : List β)) := const_c []
@[fun_prop] theorem getD_cc [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => l.getD (f x) d) := getD_c l d hf
@[fun_prop] theorem min_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => min (f x) (g x)) := by
  have : (fun x => min (f x) (g x)) = fun x => if f x ≤ g x then f x else g x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hf hg
@[fun_prop] theorem max_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => max (f x) (g x)) := by
  have : (fun x => max (f x) (g x)) = fun x => if f x ≤ g x then g x else f x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hg hf
@[fun_prop] theorem eqtrue_c {f : α → Bool} (hf : Poly f) : Poly (fun x => decide (f x = true)) := by
  simpa using hf
@[fun_prop] theorem fst_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).1) :=
  Poly.comp Poly.fst hf
@[fun_prop] theorem snd_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).2) :=
  Poly.comp Poly.snd hf

end More

end PPADSIS.SubexpSIS.Compile
end


/-! ## Part: C1_proof -/
section
namespace PPADSIS.SubexpSIS.Pebble

/-! ### Toggle runs -/

/-- The net effect of a run. -/
def eff (l : List ℕ) : Finset ℕ := app l ∅

theorem app_nil (s : Finset ℕ) : app [] s = s := rfl
theorem app_cons (j : ℕ) (l : List ℕ) (s : Finset ℕ) : app (j :: l) s = app l (tog s j) := rfl
theorem app_append (l1 l2 : List ℕ) (s : Finset ℕ) : app (l1 ++ l2) s = app l2 (app l1 s) := by
  simp [app, List.foldl_append]

theorem empty_symmDiff (t : Finset ℕ) : symmDiff (∅ : Finset ℕ) t = t := by
  ext; simp [Finset.mem_symmDiff]
theorem symmDiff_empty (t : Finset ℕ) : symmDiff t (∅ : Finset ℕ) = t := by
  ext; simp [Finset.mem_symmDiff]
theorem tog_tog (s : Finset ℕ) (j : ℕ) : tog (tog s j) j = s := by
  simp [tog, symmDiff_assoc, symmDiff_self, symmDiff_empty]

theorem app_eq (l : List ℕ) (s : Finset ℕ) : app l s = symmDiff s (eff l) := by
  induction l generalizing s with
  | nil => rw [app_nil, eff, app_nil, symmDiff_empty]
  | cons j l ih =>
    have he : eff (j :: l) = symmDiff (tog ∅ j) (eff l) := by rw [eff, app_cons, ih]
    rw [app_cons, ih, he, tog, tog, empty_symmDiff, symmDiff_assoc]

theorem eff_append (l1 l2 : List ℕ) : eff (l1 ++ l2) = symmDiff (eff l1) (eff l2) := by
  rw [eff, app_append, app_eq]; rfl

theorem eff_cons (j : ℕ) (l : List ℕ) : eff (j :: l) = symmDiff {j} (eff l) := by
  rw [eff, app_cons, app_eq]; simp [tog]

theorem eff_single (j : ℕ) : eff [j] = {j} := by
  rw [eff_cons, eff, app_nil, symmDiff_empty]

theorem eff_reverse (l : List ℕ) : eff l.reverse = eff l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, eff_append, ih, eff_single, eff_cons, symmDiff_comm]

theorem app_reverse_app (l : List ℕ) (s : Finset ℕ) : app l.reverse (app l s) = s := by
  rw [app_eq, app_eq, eff_reverse, symmDiff_assoc, symmDiff_self]
  exact symmDiff_empty s

theorem symmDiff_singleton_of_not_mem {s : Finset ℕ} {x : ℕ} (h : x ∉ s) :
    symmDiff s {x} = insert x s := by
  ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, h]

theorem mem_app {l : List ℕ} {s : Finset ℕ} {i : ℕ} (h : i ∈ app l s) : i ∈ s ∨ i ∈ l := by
  induction l generalizing s with
  | nil => exact Or.inl h
  | cons j l ih =>
    rcases ih h with h' | h'
    · simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton] at h'
      by_cases hij : i = j
      · exact Or.inr (by simp [hij])
      · exact Or.inl (by tauto)
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ### Legality and pebble counts along a run -/

/-- Every toggled `j` has `j ≥ 1` and `j - 1` pebbled at that time. -/
def Legal : List ℕ → Finset ℕ → Prop
  | [], _ => True
  | j :: l, s => 1 ≤ j ∧ j - 1 ∈ s ∧ Legal l (tog s j)

/-- Every visited configuration has at most `c` pebbles. -/
def Bnd : List ℕ → Finset ℕ → ℕ → Prop
  | [], s, c => s.card ≤ c
  | j :: l, s, c => s.card ≤ c ∧ Bnd l (tog s j) c

theorem legal_append (l1 l2 : List ℕ) (s : Finset ℕ) :
    Legal (l1 ++ l2) s ↔ Legal l1 s ∧ Legal l2 (app l1 s) := by
  induction l1 generalizing s with
  | nil => simp [Legal, app]
  | cons j l ih => simp only [List.cons_append, Legal, ih, app_cons, and_assoc]

theorem bnd_first {l : List ℕ} {s : Finset ℕ} {c : ℕ} (h : Bnd l s c) : s.card ≤ c := by
  cases l with
  | nil => exact h
  | cons j l => exact h.1

theorem bnd_append (l1 l2 : List ℕ) (s : Finset ℕ) (c : ℕ) :
    Bnd (l1 ++ l2) s c ↔ Bnd l1 s c ∧ Bnd l2 (app l1 s) c := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append, app_nil]
    exact ⟨fun h => ⟨bnd_first h, h⟩, fun h => h.2⟩
  | cons j l ih => simp only [List.cons_append, Bnd, ih, app_cons, and_assoc]

theorem legal_reverse (l : List ℕ) (s : Finset ℕ) (h : Legal l s) : Legal l.reverse (app l s) := by
  induction l generalizing s with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.reverse_cons, legal_append, app_cons]
    refine ⟨ih _ h3, ?_⟩
    rw [app_reverse_app]
    refine ⟨h1, ?_, trivial⟩
    simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton]; left; exact ⟨h2, by omega⟩

theorem bnd_last (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) : (app l s).card ≤ c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih _ h.2

theorem bnd_reverse (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) :
    Bnd l.reverse (app l s) c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih =>
    rw [List.reverse_cons, bnd_append, app_cons]
    refine ⟨ih _ h.2, ?_⟩
    rw [app_reverse_app]
    exact ⟨bnd_first h.2, by show (tog (tog s j) j).card ≤ c; rw [tog_tog]; exact h.1⟩

theorem bnd_mono {l : List ℕ} {s : Finset ℕ} {c c' : ℕ} (hc : c ≤ c') (h : Bnd l s c) : Bnd l s c' := by
  induction l generalizing s with
  | nil => exact h.trans hc
  | cons j l ih => exact ⟨h.1.trans hc, ih h.2⟩

theorem tog_symmDiff (t : Finset ℕ) (j x : ℕ) :
    tog (symmDiff t {x}) j = symmDiff (tog t j) {x} := by
  simp only [tog, symmDiff_assoc, symmDiff_comm ({x} : Finset ℕ)]

theorem legal_symmDiff {l : List ℕ} {t : Finset ℕ} {x : ℕ} (hx : ∀ j ∈ l, j - 1 ≠ x)
    (h : Legal l t) : Legal l (symmDiff t {x}) := by
  induction l generalizing t with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, ?_⟩
    · simp only [Finset.mem_symmDiff, Finset.mem_singleton]; left
      exact ⟨h2, hx j (by simp)⟩
    · rw [tog_symmDiff]; exact ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) h3

theorem card_symmDiff_singleton_le (t : Finset ℕ) (x : ℕ) : (symmDiff t {x}).card ≤ t.card + 1 := by
  by_cases hx : x ∈ t
  · have : symmDiff t {x} = t.erase x := by
      ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, hx]
    rw [this]; have := Finset.card_erase_le (s := t) (a := x); omega
  · rw [symmDiff_singleton_of_not_mem hx, Finset.card_insert_of_notMem hx]

theorem bnd_symmDiff {l : List ℕ} {t : Finset ℕ} {x c : ℕ} (h : Bnd l t c) :
    Bnd l (symmDiff t {x}) (c + 1) := by
  induction l generalizing t with
  | nil => exact (card_symmDiff_singleton_le t x).trans (by have := h; simp [Bnd] at this; omega)
  | cons j l ih =>
    refine ⟨(card_symmDiff_singleton_le t x).trans (by have := h.1; omega), ?_⟩
    rw [tog_symmDiff]; exact ih h.2

/-! ### Bennett's recursive pebbling -/

theorem eff_up (a d : ℕ) : eff (up a d) = {a + 2 ^ d} := by
  induction d generalizing a with
  | zero => simp [up, eff, app, tog]
  | succ d ih =>
    rw [up, eff_append, eff_append, eff_reverse, ih, ih, pow_succ]
    ext i; by_cases h1 : i = a + 2 ^ d <;> simp [Finset.mem_symmDiff, h1]; omega

theorem mem_up {a d j : ℕ} (h : j ∈ up a d) : a < j ∧ j ≤ a + 2 ^ d := by
  induction d generalizing a with
  | zero => simp [up] at h; omega
  | succ d ih =>
    simp only [up, List.mem_append, List.mem_reverse] at h
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rcases h with (h | h) | h
    · have := ih h; omega
    · have := ih h; have := Nat.one_le_two_pow (n := d); omega
    · have := ih h; omega

/-- The hypothesis on the start configuration: pebble at `a`, nothing beyond `a`. -/
def Hyp (a : ℕ) (s : Finset ℕ) : Prop := a ∈ s ∧ ∀ i ∈ s, i ≤ a

theorem app_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : app (up a d) s = insert (a + 2 ^ d) s := by
  rw [app_eq, eff_up, symmDiff_singleton_of_not_mem]
  intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega

theorem hyp_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : Hyp (a + 2 ^ d) (app (up a d) s) := by
  rw [app_up h]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact le_rfl
  · exact le_trans (h.2 i hi) (Nat.le_add_right _ _)

theorem legal_bnd_up (d : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (up a d) s ∧ Bnd (up a d) s (s.card + d + 1) := by
  induction d with
  | zero =>
    intro a s h
    refine ⟨⟨by omega, by simpa using h.1, trivial⟩, ?_, ?_⟩
    · omega
    · show (tog s (a + 1)).card ≤ s.card + 0 + 1
      exact (card_symmDiff_singleton_le s _).trans le_rfl
  | succ d ih =>
    intro a s h
    obtain ⟨lA, bA⟩ := ih a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lB, bB⟩ := ih (a + 2 ^ d) _ h1
    have hAs : app (up a d) s = insert (a + 2 ^ d) s := app_up h
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [hAs, Finset.card_insert_of_notMem hnot]
    have hB : app (up (a + 2 ^ d) d) (app (up a d) s) =
        symmDiff (app (up a d) s) {a + 2 ^ (d + 1)} := by
      rw [app_eq (up (a + 2 ^ d) d), eff_up, pow_succ]; congr 2; ring
    have hx : ∀ j ∈ (up a d).reverse, j - 1 ≠ a + 2 ^ (d + 1) := by
      intro j hj
      have := mem_up (List.mem_reverse.1 hj)
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have := Nat.one_le_two_pow (n := d); omega
    refine ⟨?_, ?_⟩
    · rw [up, legal_append, legal_append]
      refine ⟨⟨lA, lB⟩, ?_⟩
      rw [app_append, hB]
      exact legal_symmDiff hx (legal_reverse _ _ lA)
    · rw [up, bnd_append, bnd_append]
      refine ⟨⟨bnd_mono (by omega) bA, bnd_mono (by omega) bB⟩, ?_⟩
      rw [app_append, hB]
      exact bnd_mono (by omega) (bnd_symmDiff (bnd_reverse _ _ _ bA))

theorem length_up (a d : ℕ) : (up a d).length = 3 ^ d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [up, ih, pow_succ]; ring

/-- The pebble-count overhead of `sched` on length `L`. -/
def ovh (L : ℕ) : ℕ := if L = 0 then 0 else 2 * Nat.log 2 L + 2

theorem sched_props (L : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (sched a L) s ∧ Bnd (sched a L) s (s.card + ovh L) ∧ a + L ∈ app (sched a L) s ∧
    (∀ j ∈ sched a L, a < j ∧ j ≤ a + L) ∧ (sched a L).length ≤ 3 * L ^ 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a s h
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp only [dite_true]
    refine ⟨trivial, ?_, by simpa [app_nil] using h.1, by simp, by simp⟩
    simp [Bnd, ovh]
  · rw [sched, dif_neg hL]
    set d := Nat.log 2 L with hd
    have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
    have hlt : L < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    set L' := L - 2 ^ d with hL'
    have hL'lt : L' < 2 ^ d := by omega
    have hL'L : L' < L := by have := Nat.one_le_two_pow (n := d); omega
    obtain ⟨lU, bU⟩ := legal_bnd_up d a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lR, bR, fR, mR, nR⟩ := ih L' hL'L (a + 2 ^ d) _ h1
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [app_up h, Finset.card_insert_of_notMem hnot]
    have hovh : 1 + ovh L' ≤ 2 * d + 2 := by
      unfold ovh; split_ifs with h0
      · omega
      · have : Nat.log 2 L' < d := Nat.log_lt_of_lt_pow h0 hL'lt
        omega
    have hovhL : ovh L = 2 * d + 2 := by simp [ovh, hL, hd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [legal_append]; exact ⟨lU, lR⟩
    · rw [bnd_append]
      refine ⟨bnd_mono ?_ bU, bnd_mono ?_ bR⟩
      · rw [hovhL]; omega
      · rw [hcard, hovhL]; omega
    · rw [app_append]; have : a + 2 ^ d + L' = a + L := by omega
      rw [← this]; exact fR
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · have := mem_up hj; omega
      · have := mR j hj; omega
    · rw [List.length_append, length_up]
      have h34 : 3 ^ d ≤ (2 ^ d) ^ 2 := by
        rw [← pow_mul, pow_mul']; exact Nat.pow_le_pow_left (by norm_num) d
      have : L = 2 ^ d + L' := by omega
      rw [this]; nlinarith


open Classical

variable {X : Type} (D : Data X)

/-- Hypotheses: the RSVL promise and the schedule properties. -/
structure Data.Good : Prop where
  promise : ∀ i ≤ D.L, D.V (D.S^[i] D.v0) i = true
  init : D.I 0 = {0}
  step : ∀ k < D.T, ∀ j, (j ∈ D.I k ↔ j ∉ D.I (k + 1)) →
    1 ≤ j ∧ j - 1 ∈ D.I k ∧ j - 1 ∈ D.I (k + 1)
  bound : ∀ k ≤ D.T, ∀ i ∈ D.I k, i ≤ D.L
  final : D.L ∈ D.I D.T
  pos : 1 ≤ D.T

theorem lookup_honest (x₀ : X) (f : ℕ → X) (l : List ℕ) (i : ℕ) (hi : i ∈ l) :
    lookup x₀ (l.map (fun j => (f j, j))) i = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases h : a = i
    · subst h; simp [lookup]
    · have hi' : i ∈ l := by simpa [Ne.symm h] using hi
      have := ih hi'
      simpa [lookup, List.find?_cons, h] using this

theorem trans_honest (S : X → X) (x₀ : X) (A B : Finset ℕ)
    (h : ∀ j ∈ B, j ∉ A → 1 ≤ j ∧ j - 1 ∈ A) :
    trans S x₀ A B ((A.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i))) =
      (B.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i)) := by
  unfold trans
  apply List.map_congr_left
  intro i hi
  rw [Finset.mem_sort] at hi
  by_cases hA : i ∈ A
  · simp [hA, lookup_honest x₀ (fun j => S^[j] x₀) _ i ((Finset.mem_sort _).2 hA)]
  · obtain ⟨h1, h2⟩ := h i hi hA
    simp only [hA, if_false, lookup_honest x₀ (fun j => S^[j] x₀) _ (i - 1) ((Finset.mem_sort _).2 h2)]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp [Function.iterate_succ_apply']

variable {D}

theorem honest_valid (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.Valid (D.honest k) := by
  refine ⟨hk, ?_, ?_⟩
  · simp [Data.honest, Function.comp_def]
  · intro p hp
    simp only [Data.honest, List.mem_map, Finset.mem_sort] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hD.promise i (hD.bound k hk i hi)

theorem succ_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.succ (D.honest k) = D.honest (k + 1) := by
  have hv := honest_valid hD hk.le
  unfold Data.succ
  rw [if_pos (show D.Valid (D.honest k) ∧ (D.honest k).1 < D.T from ⟨hv, hk⟩)]
  simp only [Data.honest]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.1⟩

theorem pred_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.pred (D.honest (k + 1)) = D.honest k := by
  have hv := honest_valid hD (show k + 1 ≤ D.T by omega)
  unfold Data.pred
  rw [if_pos (show D.Valid (D.honest (k + 1)) ∧ 0 < (D.honest (k + 1)).1 from ⟨hv, Nat.succ_pos k⟩)]
  simp only [Data.honest, Nat.add_sub_cancel]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.2⟩

theorem meter_honest (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.meter (D.honest k) = k + 1 := by
  unfold Data.meter; rw [if_pos (honest_valid hD hk)]; rfl

/-- A valid vertex all of whose pebbles are honest is the honest vertex of its step. -/
theorem eq_honest_of_valid {y : Vtx X} (hv : D.Valid y) (hh : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0) :
    y = D.honest y.1 := by
  obtain ⟨k, c⟩ := y
  simp only [Data.honest, Prod.mk.injEq, true_and]
  rw [← hv.2.1, List.map_map]
  conv_lhs => rw [← List.map_id c]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext (hh p hp) rfl

theorem not_sol_of_not_valid {y : Vtx X} (hv : ¬ D.Valid y) : ¬ D.IsSol y := by
  have hs : D.succ y = y := by simp [Data.succ, hv]
  have hp : D.pred y = y := by simp [Data.pred, hv]
  have hm : D.meter y = 0 := by simp [Data.meter, hv]
  simp [Data.IsSol, hs, hp, hm]

theorem honest_ne {k l : ℕ} (h : k ≠ l) : D.honest k ≠ D.honest l := by
  simp [Data.honest, h]

/-- **Guarantee** of the abstract EOML instance. -/
theorem guarantee (hD : D.Good) :
    D.pred D.y0 = D.y0 ∧ D.y0 ≠ D.succ D.y0 ∧ D.meter D.y0 = 1 := by
  refine ⟨by simp [Data.pred, Data.y0, Data.honest], ?_, ?_⟩
  · rw [Data.y0, succ_honest hD hD.pos]; exact honest_ne (by omega)
  · simpa [Data.y0] using meter_honest hD (Nat.zero_le D.T)

theorem pred_zero : D.pred (D.honest 0) = D.honest 0 := by
  simp [Data.pred, Data.honest]

/-- An honest vertex before the last step is not a solution. -/
theorem not_sol_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : ¬ D.IsSol (D.honest k) := by
  have hs := succ_honest hD hk
  have hp := pred_honest hD hk
  have hm := meter_honest hD hk.le
  have hm1 := meter_honest hD (show k + 1 ≤ D.T by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Data.IsSol, hs, hp, pred_zero, hm, hm1, Data.y0]
    simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp' := pred_honest hD (show k' < D.T by omega)
    have hs' := succ_honest hD (show k' < D.T by omega)
    have hm' := meter_honest hD (show k' ≤ D.T by omega)
    have hne : D.honest (k' + 1) ≠ D.y0 := by rw [Data.y0]; exact honest_ne (by omega)
    simp only [Data.IsSol, hs, hp, hp', hs', hm, hm1, hm']
    push_cast
    simp only [hm', ne_eq, not_true_eq_false, false_and, false_or, or_false]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h (by ring)
    · exact h (by ring)

/-- **Decoding**: every EOML solution of the abstract line is valid and stores an RSVL solution:
a pebble `(v, i)`, `i ≤ L`, accepted by `V`, that is a sink (`i = L`) or a false positive. -/
theorem decode (hD : D.Good) {y : Vtx X} (hs : D.IsSol y) :
    D.Valid y ∧ ∃ p ∈ y.2, D.V p.1 p.2 = true ∧ p.2 ≤ D.L ∧ (p.2 = D.L ∨ p.1 ≠ D.S^[p.2] D.v0) := by
  by_cases hv : D.Valid y
  swap; · exact absurd hs (not_sol_of_not_valid hv)
  refine ⟨hv, ?_⟩
  have hidx : ∀ p ∈ y.2, p.2 ∈ D.I y.1 := by
    intro p hp
    have : p.2 ∈ y.2.map Prod.snd := List.mem_map_of_mem hp
    rwa [hv.2.1, Finset.mem_sort] at this
  by_contra hno
  have hall : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0 ∧ p.2 ≠ D.L := by
    intro p hp
    have hV := hv.2.2 p hp
    have hL := hD.bound y.1 hv.1 p.2 (hidx p hp)
    refine ⟨?_, ?_⟩
    · by_contra h; exact hno ⟨p, hp, hV, hL, Or.inr h⟩
    · intro h; exact hno ⟨p, hp, hV, hL, Or.inl h⟩
  have hy := eq_honest_of_valid hv (fun p hp => (hall p hp).1)
  have hkT : y.1 < D.T := by
    rcases Nat.lt_or_ge y.1 D.T with h | h
    · exact h
    · exfalso
      have hk : y.1 = D.T := le_antisymm hv.1 h
      have hmem : D.L ∈ y.2.map Prod.snd := by rw [hv.2.1, Finset.mem_sort, hk]; exact hD.final
      obtain ⟨p, hp, hpL⟩ := List.mem_map.1 hmem
      exact (hall p hp).2 hpL
  rw [hy] at hs
  exact not_sol_honest hD hkT hs



/-! ### The Bennett line -/

theorem legal_get : ∀ (l : List ℕ) (s : Finset ℕ), Legal l s → ∀ k (hk : k < l.length),
    1 ≤ l[k] ∧ l[k] - 1 ∈ app (l.take k) s
  | [], _, _, k, hk => by simp at hk
  | j :: l, s, h, 0, _ => ⟨h.1, h.2.1⟩
  | j :: l, s, h, k + 1, hk => by
      simpa [app_cons] using legal_get l (tog s j) h.2.2 k (by simpa using hk)

theorem bnd_get : ∀ (l : List ℕ) (s : Finset ℕ) (c : ℕ), Bnd l s c → ∀ k,
    (app (l.take k) s).card ≤ c
  | [], s, c, h, k => by rw [List.take_nil, app_nil]; exact h
  | j :: l, s, c, h, 0 => h.1
  | j :: l, s, c, h, k + 1 => by simpa [app_cons] using bnd_get l (tog s j) c h.2 k

theorem hyp0 : Hyp 0 {0} := ⟨by simp, by simp⟩

theorem step_of_legal (l : List ℕ) (s : Finset ℕ) (lg : Legal l s) (k : ℕ) (j : ℕ)
    (hj : j ∈ app (l.take k) s ↔ j ∉ app (l.take (k + 1)) s) :
    1 ≤ j ∧ j - 1 ∈ app (l.take k) s ∧ j - 1 ∈ app (l.take (k + 1)) s := by
  rcases Nat.lt_or_ge k l.length with hkl | hkl
  · have htake : l.take (k + 1) = l.take k ++ [l[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkl]; rfl
    rw [htake, app_append] at hj ⊢
    obtain ⟨h1, h2⟩ := legal_get l s lg k hkl
    have hjx : j = l[k] := by
      by_contra hne
      simp [app, tog, Finset.mem_symmDiff, hne] at hj
    subst hjx
    refine ⟨h1, h2, ?_⟩
    simp only [app, List.foldl_cons, List.foldl_nil, tog, Finset.mem_symmDiff, Finset.mem_singleton]
    left; exact ⟨h2, by omega⟩
  · rw [List.take_of_length_le hkl, List.take_of_length_le (by omega)] at hj
    exact absurd hj (by tauto)

theorem bennett_good {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) : (bennett S V v0 L).Good := by
  obtain ⟨lg, -, fin, mem, -⟩ := sched_props L 0 {0} hyp0
  refine ⟨hp, by simp [bennett, app_nil], ?_, ?_, ?_, by simp [bennett]⟩
  · intro k _ j hj
    exact step_of_legal _ _ lg k j hj
  · intro k _ i hi
    show i ≤ L
    rcases mem_app hi with hi | hi
    · simp at hi; omega
    · have := mem (i) (List.mem_of_mem_take hi); omega
  · simp only [bennett]
    rw [List.take_of_length_le (by omega)]
    simpa using fin

theorem bennett_card {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) (k : ℕ) :
    ((bennett S V v0 L).I k).card ≤ 2 * Nat.log 2 L + 3 := by
  obtain ⟨-, bd, -, -, -⟩ := sched_props L 0 {0} hyp0
  have := bnd_get _ _ _ bd k
  simp only [bennett]
  refine this.trans ?_
  simp [ovh]; split_ifs <;> omega

/-- **C1 (combinatorial core of Theorem 3.3).** For every RSVL-like instance `(S, V, v0, L)`
satisfying the promise, the Bennett line satisfies the EOML guarantee, every EOML solution of it is
a valid vertex with at most `2 log L + 3` pebbles one of which is an RSVL solution (a sink or a
false positive), and the line has at most `3 L² + 1` steps. -/
theorem C1 {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) :
    ((bennett S V v0 L).pred (bennett S V v0 L).y0 = (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).y0 ≠ (bennett S V v0 L).succ (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).meter (bennett S V v0 L).y0 = 1) ∧
    (∀ y, (bennett S V v0 L).IsSol y →
      (bennett S V v0 L).Valid y ∧ y.2.length ≤ 2 * Nat.log 2 L + 3 ∧
      ∃ p ∈ y.2, V p.1 p.2 = true ∧ p.2 ≤ L ∧ (p.2 = L ∨ p.1 ≠ S^[p.2] v0)) ∧
    (bennett S V v0 L).T ≤ 3 * L ^ 2 + 1 := by
  have hD := bennett_good S V v0 L hp
  refine ⟨guarantee hD, ?_, ?_⟩
  · intro y hs
    obtain ⟨hv, hdec⟩ := decode hD hs
    refine ⟨hv, ?_, hdec⟩
    have hlen : y.2.length = ((bennett S V v0 L).I y.1).card := by
      rw [← List.length_map (f := Prod.snd), hv.2.1, Finset.length_sort]
    rw [hlen]; exact bennett_card S V v0 L y.1
  · obtain ⟨-, -, -, -, hlen⟩ := sched_props L 0 {0} hyp0
    simp only [bennett]; omega

end PPADSIS.SubexpSIS.Pebble
end


/-! ## Part: C2_descent -/
section
namespace PPADSIS.SubexpSIS.Pebble

/-! ### Closed-form descent for `up` -/

/-- The pebbles added by the first `r` moves of `up a d` (as a list). -/
def upCfg : ℕ → ℕ → ℕ → List ℕ
  | 0, a, r => if r = 0 then [] else [a + 1]
  | d + 1, a, r =>
    if r ≤ 3 ^ d then upCfg d a r
    else if r ≤ 2 * 3 ^ d then (a + 2 ^ d) :: upCfg d (a + 2 ^ d) (r - 3 ^ d)
    else (a + 2 ^ (d + 1)) :: upCfg d a (3 * 3 ^ d - r)

/-- The `r`-th move of `up a d`. -/
def upMv : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a + 1
  | d + 1, a, r =>
    if r < 3 ^ d then upMv d a r
    else if r < 2 * 3 ^ d then upMv d (a + 2 ^ d) (r - 3 ^ d)
    else upMv d a (3 * 3 ^ d - 1 - r)

theorem eff_take_drop (l : List ℕ) (m : ℕ) : eff (l.drop m) = symmDiff (eff l) (eff (l.take m)) := by
  have h := eff_append (l.take m) (l.drop m)
  rw [List.take_append_drop] at h
  rw [h, symmDiff_comm (eff (l.take m)) (eff (l.drop m)), symmDiff_assoc, symmDiff_self]
  exact (symmDiff_empty _).symm

theorem toFinset_cons_of_not_mem {x : ℕ} {l : List ℕ} (h : x ∉ l) :
    (x :: l).toFinset = symmDiff {x} l.toFinset := by
  rw [List.toFinset_cons, symmDiff_comm, symmDiff_singleton_of_not_mem (by simpa using h)]

theorem upCfg_spec : ∀ (d a r : ℕ), r ≤ 3 ^ d →
    eff ((up a d).take r) = (upCfg d a r).toFinset ∧ (upCfg d a r).Nodup ∧
      ∀ x ∈ upCfg d a r, a < x ∧ x ≤ a + 2 ^ d
  | 0, a, r, hr => by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [upCfg, eff, app]
    · have : r = 1 := by simp at hr; omega
      subst this
      simp [upCfg, up, eff, app, tog]
  | d + 1, a, r, hr => by
    have hn : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    have hlen : (up a d).length = 3 ^ d := length_up a d
    have hlen' : (up (a + 2 ^ d) d).length = 3 ^ d := length_up _ d
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [upCfg, up]
    by_cases h1 : r ≤ 3 ^ d
    · rw [if_pos h1, List.append_assoc, List.take_append, hlen,
        show r - 3 ^ d = 0 by omega, List.take_zero, List.append_nil]
      obtain ⟨e, nd, rg⟩ := upCfg_spec d a r h1
      refine ⟨e, nd, fun x hx => ?_⟩
      have := rg x hx; omega
    rw [if_neg h1]
    by_cases h2' : r ≤ 2 * 3 ^ d
    · rw [if_pos h2']
      obtain ⟨e, nd, rg⟩ := upCfg_spec d (a + 2 ^ d) (r - 3 ^ d) (by omega)
      have hnot : a + 2 ^ d ∉ upCfg d (a + 2 ^ d) (r - 3 ^ d) := fun h => by have := rg _ h; omega
      refine ⟨?_, List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
      · rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
          List.take_append, hlen', show r - 3 ^ d - 3 ^ d = 0 by omega, List.take_zero,
          List.append_nil, eff_append, eff_up, e, toFinset_cons_of_not_mem hnot]
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := rg x hx; omega
    · rw [if_neg h2']
      obtain ⟨e, nd, rg⟩ := upCfg_spec d a (3 * 3 ^ d - r) (by omega)
      have hnot : a + 2 ^ (d + 1) ∉ upCfg d a (3 * 3 ^ d - r) := fun h => by have := rg _ h; omega
      refine ⟨?_, List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
      · have htake : (up a d ++ up (a + 2 ^ d) d ++ (up a d).reverse).take r =
            up a d ++ up (a + 2 ^ d) d ++ ((up a d).drop (3 * 3 ^ d - r)).reverse := by
          rw [List.take_append, List.length_append, hlen, hlen',
            List.take_of_length_le (by rw [List.length_append, hlen, hlen']; omega), List.take_reverse, hlen]
          rw [show 3 ^ d - (r - (3 ^ d + 3 ^ d)) = 3 * 3 ^ d - r by omega]
        rw [htake, eff_append, eff_append, eff_reverse, eff_take_drop, eff_up, eff_up, e,
          toFinset_cons_of_not_mem hnot]
        rw [show a + 2 ^ d + 2 ^ d = a + 2 ^ (d + 1) by omega]
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := rg x hx; omega

theorem upMv_spec : ∀ (d a r : ℕ), r < 3 ^ d → (up a d)[r]? = some (upMv d a r)
  | 0, a, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this; rfl
  | d + 1, a, r, hr => by
    have hlen : (up a d).length = 3 ^ d := length_up a d
    have hlen' : (up (a + 2 ^ d) d).length = 3 ^ d := length_up _ d
    have hn : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    simp only [upMv, up]
    by_cases h1 : r < 3 ^ d
    · rw [if_pos h1, List.append_assoc, List.getElem?_append_left (by omega)]
      exact upMv_spec d a r h1
    rw [if_neg h1, List.append_assoc, List.getElem?_append_right (by omega), hlen]
    by_cases h2 : r < 2 * 3 ^ d
    · rw [if_pos h2, List.getElem?_append_left (by omega)]
      exact upMv_spec d (a + 2 ^ d) (r - 3 ^ d) (by omega)
    · rw [if_neg h2, List.getElem?_append_right (by omega), hlen', List.getElem?_reverse (by omega), hlen,
        show 3 ^ d - 1 - (r - 3 ^ d - 3 ^ d) = 3 * 3 ^ d - 1 - r by omega]
      exact upMv_spec d a (3 * 3 ^ d - 1 - r) (by omega)


/-! ### Closed-form descent for `sched` -/

/-- The pebbles added by the first `k` moves of `sched a L`. -/
def schedCfg (a L k : ℕ) : List ℕ :=
  if h : L = 0 then [] else
    if k ≤ 3 ^ Nat.log 2 L then upCfg (Nat.log 2 L) a k
    else (a + 2 ^ Nat.log 2 L) :: schedCfg (a + 2 ^ Nat.log 2 L) (L - 2 ^ Nat.log 2 L) (k - 3 ^ Nat.log 2 L)
termination_by L
decreasing_by have := Nat.pow_log_le_self 2 h; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega

theorem schedCfg_spec (L : ℕ) : ∀ (a k : ℕ),
    eff ((sched a L).take k) = (schedCfg a L k).toFinset ∧ (schedCfg a L k).Nodup ∧
      ∀ x ∈ schedCfg a L k, a < x ∧ x ≤ a + L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a k
  by_cases hL : L = 0
  · subst hL; rw [sched, schedCfg]; simp [eff, app]
  rw [sched, schedCfg, dif_neg hL, dif_neg hL]
  set d := Nat.log 2 L with hd
  have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlen : (up a d).length = 3 ^ d := length_up a d
  by_cases hk : k ≤ 3 ^ d
  · rw [if_pos hk, List.take_append, hlen, show k - 3 ^ d = 0 by omega, List.take_zero, List.append_nil]
    obtain ⟨e, nd, rg⟩ := upCfg_spec d a k hk
    exact ⟨e, nd, fun x hx => by have := rg x hx; omega⟩
  · rw [if_neg hk, List.take_append, hlen, List.take_of_length_le (by omega), eff_append, eff_up]
    obtain ⟨e, nd, rg⟩ := ih (L - 2 ^ d) (by omega) (a + 2 ^ d) (k - 3 ^ d)
    have hnot : a + 2 ^ d ∉ schedCfg (a + 2 ^ d) (L - 2 ^ d) (k - 3 ^ d) := fun h => by have := rg _ h; omega
    refine ⟨by rw [e, toFinset_cons_of_not_mem hnot], List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := rg x hx; omega

/-- **The pebble set at step `k` of the Bennett line**, in closed form. -/
def cfgList (L k : ℕ) : List ℕ := 0 :: schedCfg 0 L k

theorem bennett_I {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    (bennett S V v0 L).I k = (cfgList L k).toFinset ∧ (cfgList L k).Nodup := by
  obtain ⟨e, nd, rg⟩ := schedCfg_spec L 0 k
  have h0 : 0 ∉ schedCfg 0 L k := fun h => by have := rg 0 h; omega
  refine ⟨?_, List.nodup_cons.2 ⟨h0, nd⟩⟩
  show app ((sched 0 L).take k) {0} = _
  rw [app_eq, e, cfgList, toFinset_cons_of_not_mem h0]


/-! ### The descent as an iterated state machine -/

theorem size_eq_log (n : ℕ) (h : n ≠ 0) : Nat.size n = Nat.log 2 n + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  · exact Nat.lt_size.2 (Nat.pow_log_le_self 2 h)

/-- The state: phase (0 schedule, 1 `up`, 2 done), base `a`, remaining length, the depth as a unary
list, the step counter, and the pebbles found so far. -/
abbrev DS := ℕ × ℕ × ℕ × List Unit × ℕ × List ℕ

/-- One step of the descent. -/
def dstep (s : DS) : DS :=
  if s.1 = 0 then
    if s.2.2.1 = 0 then (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 3 ^ (Nat.size s.2.2.1 - 1) then
      (1, s.2.1, s.2.2.1, List.replicate (Nat.size s.2.2.1 - 1) (), s.2.2.2.2.1, s.2.2.2.2.2)
    else (0, s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.1 - 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.1,
      s.2.2.2.2.1 - 3 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.2.2 ++ [s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1)])
  else if s.1 = 1 then
    if s.2.2.2.1.length = 0 then
      (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2 ++ (if s.2.2.2.2.1 = 0 then [] else [s.2.1 + 1]))
    else if s.2.2.2.2.1 ≤ 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 2 * 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1 + 2 ^ s.2.2.2.1.tail.length, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1 - 3 ^ s.2.2.2.1.tail.length,
        s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.tail.length])
    else (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, 3 * 3 ^ s.2.2.2.1.tail.length - s.2.2.2.2.1,
      s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.length])
  else s

theorem dstep_done (a Lr : ℕ) (dl : List Unit) (r : ℕ) (acc : List ℕ) :
    ∀ j, dstep^[j] (2, a, Lr, dl, r, acc) = (2, a, Lr, dl, r, acc)
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, show dstep (2, a, Lr, dl, r, acc) = (2, a, Lr, dl, r, acc) from rfl,
      dstep_done a Lr dl r acc j]

/-- In phase 1, `d + 1` steps run the `up` descent. -/
theorem dstep_up : ∀ (d a Lr r : ℕ) (acc : List ℕ) (j : ℕ), d + 1 ≤ j →
    (dstep^[j] (1, a, Lr, List.replicate d (), r, acc)).2.2.2.2.2 = acc ++ upCfg d a r
  | 0, a, Lr, r, acc, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have : dstep (1, a, Lr, List.replicate 0 (), r, acc) =
        (2, a, Lr, [], r, acc ++ (if r = 0 then [] else [a + 1])) := by simp [dstep]
    rw [this, dstep_done]
    simp [upCfg]
  | d + 1, a, Lr, r, acc, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [upCfg]
    by_cases h1 : r ≤ 3 ^ d
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) = (1, a, Lr, List.replicate d (), r, acc) := by
        simp [dstep, h1]
      rw [this, dstep_up d a Lr r acc j' (by omega), if_pos h1]
    by_cases h2 : r ≤ 2 * 3 ^ d
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) =
          (1, a + 2 ^ d, Lr, List.replicate d (), r - 3 ^ d, acc ++ [a + 2 ^ d]) := by
        simp [dstep, h1, h2]
      rw [this, dstep_up d _ Lr _ _ j' (by omega), if_neg h1, if_pos h2]; simp
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) =
          (1, a, Lr, List.replicate d (), 3 * 3 ^ d - r, acc ++ [a + 2 ^ (d + 1)]) := by
        simp [dstep, h1, h2]
      rw [this, dstep_up d _ Lr _ _ j' (by omega), if_neg h1, if_neg h2]; simp

/-- In phase 0, `2 size(Lr) + 2` steps run the whole schedule descent. -/
theorem dstep_sched (Lr : ℕ) : ∀ (a r : ℕ) (dl : List Unit) (acc : List ℕ) (j : ℕ), 2 * Nat.size Lr + 2 ≤ j →
    (dstep^[j] (0, a, Lr, dl, r, acc)).2.2.2.2.2 = acc ++ schedCfg a Lr r := by
  induction Lr using Nat.strong_induction_on with
  | _ Lr ih =>
  intro a r dl acc j hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  by_cases hL : Lr = 0
  · subst hL
    have : dstep (0, a, 0, dl, r, acc) = (2, a, 0, dl, r, acc) := by simp [dstep]
    rw [this, dstep_done, schedCfg]; simp
  have hs := size_eq_log Lr hL
  set d := Nat.log 2 Lr with hd
  have hpow : 2 ^ d ≤ Lr := Nat.pow_log_le_self 2 hL
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [schedCfg, dif_neg hL]
  by_cases hk : r ≤ 3 ^ d
  · have : dstep (0, a, Lr, dl, r, acc) = (1, a, Lr, List.replicate d (), r, acc) := by
      simp [dstep, hL, hs, hk]
    rw [this, dstep_up d a Lr r acc j' (by omega), if_pos hk]
  · have : dstep (0, a, Lr, dl, r, acc) =
        (0, a + 2 ^ d, Lr - 2 ^ d, dl, r - 3 ^ d, acc ++ [a + 2 ^ d]) := by
      simp [dstep, hL, hs, hk]
    have hlt : Lr - 2 ^ d < 2 ^ d := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Lr
      rw [← hd, pow_succ] at this; omega
    have hsz : Nat.size (Lr - 2 ^ d) ≤ d := Nat.size_le.2 hlt
    rw [this, ih (Lr - 2 ^ d) (by omega) _ _ _ _ j' (by omega), if_neg hk]; simp [← hd]

/-- **The pebble set by iteration.** -/
def cfgIt (L k : ℕ) : List ℕ := 0 :: (dstep^[2 * Nat.size L + 2] (0, 0, L, [], k, [])).2.2.2.2.2

theorem cfgIt_eq (L k : ℕ) : cfgIt L k = cfgList L k := by
  unfold cfgIt cfgList
  rw [dstep_sched L 0 k [] [] _ le_rfl]; rfl

end PPADSIS.SubexpSIS.Pebble
end


/-! ## Part: C2_poly -/
section
namespace PPADSIS.SubexpSIS.Pebble
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

section PowPoly
variable {α : Type} [Coding α]

theorem size_poly : Poly Nat.size := ⟨PolyProgram.natSize⟩

theorem value_pow2 (n : ℕ) : Word.value (List.replicate n false ++ [true]) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Word.value_cons, ih, pow_succ]; ring

@[fun_prop] theorem pow2len_c {g : α → List Unit} (hg : Poly g) : Poly (fun x => 2 ^ (g x).length) := by
  have e : (fun x => 2 ^ (g x).length) = fun x => Word.value ((g x).map (fun _ => false) ++ [true]) := by
    funext x; rw [← value_pow2]; congr 2; simp [List.map_const']
  rw [e]
  have hv : Poly Word.value := ⟨BooleanLists.valueProgram⟩
  refine Poly.comp hv (app_c ?_ (const_c _))
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => false) (as := g) (const_c false) hg

@[fun_prop] theorem pow3len_c {g : α → List Unit} (hg : Poly g) : Poly (fun x => 3 ^ (g x).length) := by
  have e : (fun x => 3 ^ (g x).length) = fun x => (g x).foldl (fun acc _ => 3 * acc) 1 := by
    funext x
    have : ∀ (l : List Unit) (c : ℕ), l.foldl (fun acc _ => 3 * acc) c = 3 ^ l.length * c := by
      intro l; induction l with
      | nil => intro c; simp
      | cons u l ih => intro c; simp [List.foldl_cons, ih, pow_succ]; ring
    rw [this]; ring
  rw [e]
  refine FptBridge.poly_foldl_grow (op := fun (_ : α) (acc : ℕ) (_ : Unit) => 3 * acc)
    (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) (g := fun p : α × (ℕ × Unit) => (3, p.2.1)) Poly.nat_mul
      (Poly.pair (const_c 3) (Poly.comp Poly.fst Poly.snd))) hg (const_c 1) 0 (Polynomial.C 2) ?_
  intro a g b
  change (Nat.bits (3 * g)).length ≤ (Nat.bits g).length + 0 * _ + Polynomial.eval _ (Polynomial.C 2)
  have e1 : ∀ n : ℕ, n.bits.length = Nat.size n := fun n => by rw [Nat.size_eq_bits_len]
  rw [e1, e1, Polynomial.eval_C, Nat.zero_mul, Nat.add_zero]
  rw [Nat.size_le]
  calc 3 * g < 4 * 2 ^ Nat.size g := by have := Nat.lt_size_self g; omega
    _ = 2 ^ (Nat.size g + 2) := by ring

theorem rep_size (n : ℕ) : List.replicate (Nat.size n - 1) () = (Nat.bits n).tail.map (fun _ => ()) := by
  rw [List.map_const', List.length_tail, Nat.size_eq_bits_len]

@[fun_prop] theorem repsz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => List.replicate (Nat.size (f x) - 1) ()) := by
  have e : (fun x => List.replicate (Nat.size (f x) - 1) ()) = fun x => (Nat.bits (f x)).tail.map (fun _ => ()) := by
    funext x; exact rep_size _
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Bool) => ()) (as := fun x => (Nat.bits (f x)).tail) (const_c ())
    (Poly.comp Poly.list_tail (Poly.comp bits_poly hf))

@[fun_prop] theorem pow2sz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => 2 ^ (Nat.size (f x) - 1)) := by
  have := pow2len_c (repsz_c hf); simpa using this
@[fun_prop] theorem pow3sz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => 3 ^ (Nat.size (f x) - 1)) := by
  have := pow3len_c (repsz_c hf); simpa using this
@[fun_prop] theorem tail_c {β : Type} [Coding β] [Inhabited β] {g : α → List β} (hg : Poly g) :
    Poly (fun x => (g x).tail) := Poly.comp Poly.list_tail hg

end PowPoly

attribute [fun_prop] and_c cons_c min_c max_c fst_c snd_c getD_cc eqtrue_c

theorem dstep_poly : Poly dstep := by
  unfold dstep
  fun_prop


/-! ### The run invariant -/

def DInv (L k j : ℕ) (s : DS) : Prop :=
  s.1 ≤ 2 ∧ s.2.1 ≤ L ∧ s.2.2.1 ≤ L ∧ s.2.2.2.1.length ≤ Nat.size L ∧ s.2.2.2.2.1 ≤ k + 3 ^ Nat.size L ∧
  (∀ x ∈ s.2.2.2.2.2, x ≤ 2 * L + 1) ∧ s.2.2.2.2.2.length ≤ j ∧
  (s.1 = 0 → s.2.1 + s.2.2.1 ≤ L) ∧ (s.1 = 1 → s.2.1 + 2 ^ s.2.2.2.1.length ≤ L)

theorem pow_size_sub_le (n : ℕ) (h : n ≠ 0) : 2 ^ (Nat.size n - 1) ≤ n := by
  rw [size_eq_log n h, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 h

theorem dinv_step {L k j : ℕ} {s : DS} (h : DInv L k j s) : DInv L k (j + 1) (dstep s) := by
  obtain ⟨ph, a, Lr, dl, r, acc⟩ := s
  obtain ⟨hph, ha, hLr, hdl, hr, hacc, hlen, h0, h1⟩ := h
  simp only at hph ha hLr hdl hr hacc hlen h0 h1
  have hsL : Nat.size Lr ≤ Nat.size L := Nat.size_le_size hLr
  have hpow3 : ∀ t, t ≤ Nat.size L → 3 ^ t ≤ 3 ^ Nat.size L := fun t ht => Nat.pow_le_pow_right (by norm_num) ht
  unfold dstep
  simp only
  split_ifs with p0 pL pk p1 pd pr1 pr2 <;> unfold DInv <;> dsimp only
  · exact ⟨by omega, ha, hLr, hdl, hr, hacc, by omega, fun h => by omega, fun h => by omega⟩
  · have hp := pow_size_sub_le Lr pL
    exact ⟨by omega, ha, hLr, by simp; omega, hr, hacc, by omega, fun h => by omega,
      fun _ => by simp; have := h0 p0; omega⟩
  · have hp := pow_size_sub_le Lr pL
    have := h0 p0
    have hs1 : Lr - 2 ^ (Nat.size Lr - 1) ≤ Lr := Nat.sub_le _ _
    have hs2 : r - 3 ^ (Nat.size Lr - 1) ≤ r := Nat.sub_le _ _
    have hs3 : a + 2 ^ (Nat.size Lr - 1) + (Lr - 2 ^ (Nat.size Lr - 1)) = a + Lr := by omega
    refine ⟨by omega, by omega, by omega, hdl, by omega, ?_, by simp; omega, fun _ => by omega, fun h => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · simp at hx; omega
  · have := h1 p1
    refine ⟨by omega, ha, hLr, hdl, hr, ?_, by simp; omega, fun h => by omega, fun h => by omega⟩
    intro x hx
    simp only [List.append_nil] at hx
    exact hacc x hx
  · have := h1 p1
    have h2 : 2 ^ dl.length ≥ 1 := Nat.one_le_two_pow
    refine ⟨by omega, ha, hLr, hdl, hr, ?_, by simp; omega, fun h => by omega, fun h => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have hp : 2 ^ dl.tail.length ≤ 2 ^ dl.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, ha, hLr, by omega, hr, hacc, by omega, fun h => by omega, fun _ => by omega⟩
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have e2 : 2 ^ dl.length = 2 ^ dl.tail.length + 2 ^ dl.tail.length := by rw [← hl, pow_succ]; ring
    refine ⟨by omega, by omega, hLr, by omega, by omega, ?_, by simp; omega, fun h => by omega, fun _ => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have e3 : 3 * 3 ^ dl.tail.length = 3 ^ dl.length := by rw [← hl, pow_succ]; ring
    have hp2 : 2 ^ dl.tail.length ≤ 2 ^ dl.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hpow3 dl.length hdl
    refine ⟨by omega, ha, hLr, by omega, by omega, ?_, by simp; omega, fun h => by omega, fun _ => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · exact ⟨hph, ha, hLr, hdl, hr, hacc, by omega, h0, h1⟩

theorem dinv_iter (L k : ℕ) : ∀ j, DInv L k j (dstep^[j] (0, 0, L, [], k, []))
  | 0 => ⟨by simp, by simp, le_rfl, by simp, by simp, by simp, by simp, fun _ => by simp, fun h => by simp at h⟩
  | j + 1 => by rw [Function.iterate_succ_apply']; exact dinv_step (dinv_iter L k j)


/-! ### Encoding sizes and the polynomial-time descent -/

theorem bits_len (n : ℕ) : (Nat.bits n).length = Nat.size n := by rw [Nat.size_eq_bits_len]

theorem enc_list_le {β : Type} (e : β → List Bool) (l : List β) (M : ℕ) (h : ∀ x ∈ l, (e x).length ≤ M) :
    (encodeList e l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encodeList]
  | cons x l ih =>
    rw [EncodedList.cons_length]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons]; nlinarith

theorem enc_units (l : List Unit) : (encodeList (fun _ : Unit => ([] : List Bool)) l).length = l.length := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [EncodedList.cons_length, ih]; simp; ring

theorem enc_pair_len {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length enc enc x
theorem enc_nat_len (n : ℕ) : (enc n).length = Nat.size n := bits_len n

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.size x ≤ Nat.size y := Nat.size_le_size h

theorem dstate_size {L k j : ℕ} {s : DS} (h : DInv L k j s) (hj : j ≤ 2 * Nat.size L + 2) :
    (enc s).length ≤ (2 * (enc (L, k)).length + 6) ^ 2 := by
  obtain ⟨ph, a, Lr, dl, r, acc⟩ := s
  obtain ⟨hph, ha, hLr, hdl, hr, hacc, hlen, -, -⟩ := h
  simp only at hph ha hLr hdl hr hacc hlen
  have hn : (enc (L, k)).length = 2 * (Nat.size L) + 1 + (Nat.size k) := by
    show (encodePair enc enc (L, k)).length = _
    rw [encodePair_length]; show 2 * (Nat.bits L).length + 1 + (Nat.bits k).length = _
    rw [bits_len, bits_len]
  have hph' : Nat.size ph ≤ 2 := Nat.size_le.2 (by omega)
  have ha' : Nat.size a ≤ (Nat.size L) := size_le_of_le ha
  have hLr' : Nat.size Lr ≤ (Nat.size L) := size_le_of_le hLr
  have hr' : Nat.size r ≤ (Nat.size k) + 2 * (Nat.size L) + 1 := by
    rw [Nat.size_le]
    have h1 : k < 2 ^ (Nat.size k) := Nat.lt_size_self k
    have h2 : 3 ^ (Nat.size L) ≤ 2 ^ (2 * (Nat.size L)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) (Nat.size L)
    have h3 : 2 ^ (Nat.size k) ≤ 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2 * (Nat.size L)) ≤ 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : r < 2 ^ ((Nat.size k) + 2 * (Nat.size L)) + 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := by omega
    rw [pow_succ]; omega
  have hx' : ∀ x ∈ acc, (enc x).length ≤ (Nat.size L) + 1 := by
    intro x hx
    show (Nat.bits x).length ≤ _
    rw [bits_len, Nat.size_le]
    have := hacc x hx
    have := Nat.lt_size_self L
    rw [pow_succ]; omega
  have hacc' : (enc acc).length ≤ acc.length * (2 * ((Nat.size L) + 1) + 1) := enc_list_le Nat.bits acc ((Nat.size L) + 1) hx'
  have hdl' : (enc dl).length = dl.length := enc_units dl
  have hs : (enc (ph, a, Lr, dl, r, acc)).length =
      2 * Nat.size ph + 1 + (2 * Nat.size a + 1 + (2 * Nat.size Lr + 1 + (2 * (enc dl).length + 1 +
        (2 * Nat.size r + 1 + (enc acc).length)))) := by
    simp only [enc_pair_len, enc_nat_len]
  rw [hs, hn]
  have : acc.length * (2 * ((Nat.size L) + 1) + 1) ≤ (2 * (Nat.size L) + 2) * (2 * (Nat.size L) + 3) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem foldl_rep (n : ℕ) (s : DS) : (List.replicate n ()).foldl (fun s _ => dstep s) s = dstep^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- **The closed-form pebble set is polynomial-time.** -/
theorem cfgIt_poly : Poly (fun x : ℕ × ℕ => cfgIt x.1 x.2) := by
  have hxs : Poly (fun x : ℕ × ℕ => List.replicate (2 * Nat.size x.1 + 2) ()) := by
    have e : (fun x : ℕ × ℕ => List.replicate (2 * Nat.size x.1 + 2) ()) =
        fun x => (Nat.bits x.1 ++ Nat.bits x.1).map (fun _ => ()) ++ [(), ()] := by
      funext x
      rw [unit_list_eq ((Nat.bits x.1 ++ Nat.bits x.1).map (fun _ => ()) ++ [(), ()])]
      congr 1; simp [bits_len]; ring
    rw [e]
    refine app_c ?_ (const_c _)
    exact Poly.list_map (f := fun (_ : ℕ × ℕ) (_ : Bool) => ()) (as := fun x => Nat.bits x.1 ++ Nat.bits x.1)
      (const_c ()) (app_c (Poly.comp bits_poly Poly.fst) (Poly.comp bits_poly Poly.fst))
  have hfold : Poly (fun x : ℕ × ℕ => (List.replicate (2 * Nat.size x.1 + 2) ()).foldl (fun s _ => dstep s)
      ((0, 0, x.1, [], x.2, []) : DS)) := by
    refine FptBridge.poly_foldl (op := fun (_ : ℕ × ℕ) (s : DS) (_ : Unit) => dstep s)
      (Poly.comp dstep_poly (Poly.comp Poly.fst Poly.snd)) hxs (by fun_prop)
      ((2 * Polynomial.X + Polynomial.C 6) ^ 2) ?_
    intro x pre suf hps
    have hpre : pre = List.replicate pre.length () := unit_list_eq pre
    have hlen : pre.length ≤ 2 * Nat.size x.1 + 2 := by
      have := congrArg List.length hps; simp at this; omega
    rw [hpre, foldl_rep]
    have := dstate_size (dinv_iter x.1 x.2 pre.length) hlen
    simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul] using this
  have e : (fun x : ℕ × ℕ => cfgIt x.1 x.2) = fun x => 0 :: ((List.replicate (2 * Nat.size x.1 + 2) ()).foldl
      (fun s _ => dstep s) ((0, 0, x.1, [], x.2, []) : DS)).2.2.2.2.2 := by
    funext x; rw [foldl_rep]; rfl
  rw [e]
  fun_prop

end PPADSIS.SubexpSIS.Pebble
end


/-! ## Part: C3_parse -/
section
/-! # Parsing the self-delimiting codes `encNat` and `encStr` in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

/-- Number of `(true, b)` pairs before the terminating `false`. -/
def pCnt (w : List Bool) : ℕ := (List.range (w.length + 1)).findIdx (fun j => !(w[2 * j]?.getD false))
/-- The bits carried by those pairs. -/
def pBits (w : List Bool) : List Bool := (List.range (pCnt w)).map (fun j => w[2 * j + 1]?.getD false)
/-- Length of the leading code. -/
def pLen (w : List Bool) : ℕ := 2 * pCnt w + 1
def natVal (w : List Bool) : ℕ := Word.value (pBits w)

theorem pair_get (x rest : List Bool) :
    (∀ j < x.length, (x.flatMap (fun b => [true, b]) ++ rest)[2 * j]? = some true ∧
      (x.flatMap (fun b => [true, b]) ++ rest)[2 * j + 1]? = x[j]?) ∧
    ∀ i, (x.flatMap (fun b => [true, b]) ++ rest)[2 * x.length + i]? = rest[i]? := by
  induction x with
  | nil => simp
  | cons b x ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun j hj => ?_, fun i => ?_⟩
    · cases j with
      | zero => simp
      | succ j =>
        have := h1 j (by simpa using hj)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 2 by ring]
        simp only [List.getElem?_cons_succ, List.length_cons, List.getElem?_cons_succ] at *
        simpa [List.append_assoc] using this
    · have := h2 i
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc, List.length_cons] at this ⊢
      rw [show 2 * (x.length + 1) + i = 2 * x.length + i + 1 + 1 by ring]
      simpa [List.append_assoc] using this

theorem enc_get (x rest : List Bool) :
    (∀ j < x.length, (encStr x ++ rest)[2 * j]? = some true ∧ (encStr x ++ rest)[2 * j + 1]? = x[j]?) ∧
    (encStr x ++ rest)[2 * x.length]? = some false ∧
    ∀ i, (encStr x ++ rest)[2 * x.length + 1 + i]? = rest[i]? := by
  obtain ⟨h1, h2⟩ := pair_get x (false :: rest)
  unfold encStr
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨h1, by simpa using h2 0, fun i => by rw [show 2 * x.length + 1 + i = 2 * x.length + (i + 1) by ring, h2]; simp⟩

theorem pCnt_enc (x rest : List Bool) : pCnt (encStr x ++ rest) = x.length := by
  obtain ⟨h1, h2, -⟩ := enc_get x rest
  unfold pCnt
  have hlen : x.length < (List.range ((encStr x ++ rest).length + 1)).length := by
    simp [encStr]; omega
  rw [List.findIdx_eq hlen]
  refine ⟨by simp [h2], fun j hj => ?_⟩
  have := (h1 j (by simpa using hj)).1
  simp [this]

theorem pBits_enc (x rest : List Bool) : pBits (encStr x ++ rest) = x := by
  obtain ⟨h1, -, -⟩ := enc_get x rest
  unfold pBits; rw [pCnt_enc]
  apply List.ext_getElem (by simp)
  intro j hj _
  simp at hj
  simp [(h1 j hj).2, hj]

theorem drop_enc (x rest : List Bool) : (encStr x ++ rest).drop (pLen (encStr x ++ rest)) = rest := by
  unfold pLen; rw [pCnt_enc]
  have : (encStr x).length = 2 * x.length + 1 := by simp [encStr]; ring
  rw [← this, List.drop_left]

theorem encNat_eq (a : ℕ) : encNat a = encStr (Nat.bits a) := rfl

theorem natVal_enc (a : ℕ) (rest : List Bool) : natVal (encNat a ++ rest) = a := by
  rw [encNat_eq, natVal, pBits_enc, Word.value_bits]

attribute [fun_prop] range_c

section P
variable {α : Type} [Coding α]

theorem range_succ_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => List.range ((w x).length + 1)) := by
  have e : (fun x => List.range ((w x).length + 1)) = fun x => List.range ((w x) ++ [false]).length := by
    funext x; simp
  rw [e]; exact range_c (app_c hw (const_c _))

theorem take_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).take (n x)) := Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)

theorem drop_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).drop (n x)) := Poly.comp QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)

@[fun_prop] theorem pCnt_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pCnt (w x)) := by
  unfold pCnt
  exact Poly.list_findIdx (f := fun x (j : ℕ) => !((w x)[2 * j]?.getD false)) (by fun_prop) (range_succ_c hw)

theorem pCnt_le (w : List Bool) : pCnt w ≤ w.length + 1 := by
  unfold pCnt
  have := List.findIdx_le_length (p := fun j => !(w[2 * j]?.getD false)) (xs := List.range (w.length + 1))
  simpa using this

@[fun_prop] theorem pBits_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pBits (w x)) := by
  have e : (fun x => pBits (w x)) = fun x =>
      ((List.range ((w x).length + 1)).take (pCnt (w x))).map (fun j => (w x)[2 * j + 1]?.getD false) := by
    funext x; unfold pBits; rw [List.take_range, min_eq_left (pCnt_le _)]
  rw [e]
  exact Poly.list_map (f := fun x (j : ℕ) => (w x)[2 * j + 1]?.getD false) (by fun_prop)
    (take_c (range_succ_c hw) (pCnt_c hw))

@[fun_prop] theorem pLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pLen (w x)) := by
  unfold pLen; fun_prop

@[fun_prop] theorem natVal_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => natVal (w x)) := by
  unfold natVal
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ (pBits_c hw)

end P

/-! ### Sequences of tokens -/

/-- One step of the token scan: record the current position and jump over the token there
(positions are capped at the length of the word). -/
def seqStep (tl : List Bool → ℕ) (w : List Bool) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  (min (s.1 + tl (w.drop s.1)) w.length, s.2 ++ [s.1])

/-- The start positions of `k` consecutive tokens beginning at `p0` (at most `|w|` of them). -/
def seqPos (tl : List Bool → ℕ) (w : List Bool) (p0 k : ℕ) : ℕ × List ℕ :=
  ((w.take k).map (fun _ => ())).foldl (fun s _ => seqStep tl w s) (min p0 w.length, [])

theorem seq_fold {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β) :
    ∀ (ts : List (List Bool)) (pre rest : List Bool) (acc : List ℕ),
      (∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length) →
      let w := pre ++ ts.flatten ++ rest
      let s := (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s) (pre.length, acc)
      s.1 = pre.length + ts.flatten.length ∧
        s.2.map (fun p => dec (w.drop p)) = acc.map (fun p => dec (w.drop p)) ++ ts.map dec
  | [], pre, rest, acc, _ => by simp
  | t :: ts, pre, rest, acc, hts => by
    intro w s
    have ht := hts t (by simp)
    have hw : w = (pre ++ t) ++ ts.flatten ++ rest := by simp [w]
    have hd : w.drop pre.length = t ++ (ts.flatten ++ rest) := by simp [w]
    have hstep : seqStep tl w (pre.length, acc) = ((pre ++ t).length, acc ++ [pre.length]) := by
      unfold seqStep
      rw [hd, (ht _).2]; simp [w]
    have ih := seq_fold tl dec ts (pre ++ t) rest (acc ++ [pre.length]) (fun t' h' => hts t' (by simp [h']))
    simp only at ih
    rw [← hw] at ih
    have hs : s = (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s)
        ((pre ++ t).length, acc ++ [pre.length]) := by
      simp only [s, List.length_cons, List.replicate_succ, List.foldl_cons, hstep]
    rw [hs]
    refine ⟨by rw [ih.1]; simp; ring, ?_⟩
    rw [ih.2]
    simp [hd, (ht _).1]

theorem seqPos_spec {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β)
    (ts : List (List Bool)) (hts : ∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length)
    (hne : ∀ t ∈ ts, t ≠ []) (pre rest : List Bool) :
    let w := pre ++ ts.flatten ++ rest
    (seqPos tl w pre.length ts.length).1 = pre.length + ts.flatten.length ∧
      (seqPos tl w pre.length ts.length).2.map (fun p => dec (w.drop p)) = ts.map dec := by
  intro w
  have hk : ts.length ≤ ts.flatten.length := by
    clear hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have := List.length_pos_iff.2 (hne t (by simp))
      have := ih (fun t' ht' => hne t' (by simp [ht']))
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega
  have hrep : (w.take ts.length).map (fun _ => ()) = List.replicate ts.length () := by
    rw [List.map_const', List.length_take]; congr 1; simp only [w, List.length_append]; omega
  have hmin : min pre.length w.length = pre.length := by simp only [w, List.length_append]; omega
  unfold seqPos; rw [hrep, hmin]
  have := seq_fold tl dec ts pre rest [] hts
  simp only at this
  have hw : w = pre ++ (ts.flatten ++ rest) := by simp [w]
  rw [hw]
  simpa using this

section SP
variable {α : Type} [Coding α]

theorem enc_bool_list (l : List Bool) : (enc l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (encodeList enc (b :: l)).length = _
    rw [EncodedList.cons_length]; change _ + (enc l).length = _; rw [ih]; simp [enc, Coding.encode, encodeBool]; ring

theorem seqPos_poly (tl : List Bool → ℕ) (htl : Poly tl) :
    Poly (fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) := by
  unfold seqPos
  have hst : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => seqStep tl p.1.1 p.2.1) := by
    unfold seqStep
    have h1 : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => tl (p.1.1.drop p.2.1.1)) :=
      Poly.comp htl (drop_c (by fun_prop) (by fun_prop))
    refine Poly.pair (min_c (add_c (by fun_prop) h1) (len_c (by fun_prop))) (app_c (by fun_prop) (cons_c (by fun_prop) (const_c [])))
  refine FptBridge.poly_foldl (op := fun (a : List Bool × ℕ × ℕ) s (_ : Unit) => seqStep tl a.1 s) hst
    (Poly.list_map (f := fun (_ : List Bool × ℕ × ℕ) (_ : Bool) => ()) (const_c ())
      (take_c (by fun_prop) (by fun_prop))) (by fun_prop) ((Polynomial.X + 2) ^ 3) ?_
  intro a pre suf hps
  -- invariant: position ≤ |w|, all recorded positions ≤ |w|, at most |pre| of them
  have inv : ∀ (l : List Unit), l.length ≤ a.1.length →
      let s := l.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
      s.1 ≤ a.1.length ∧ (∀ p ∈ s.2, p ≤ a.1.length) ∧ s.2.length = l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l u ih =>
      intro hl
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set s0 := List.foldl (fun s x => seqStep tl a.1 s) (min a.2.1 a.1.length, []) l
      have e : seqStep tl a.1 s0 = (min (s0.1 + tl (a.1.drop s0.1)) a.1.length, s0.2 ++ [s0.1]) := rfl
      rw [e]
      refine ⟨min_le_right _ _, fun p hp => ?_, by simp [h3]⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact h2 p hp
      · simp at hp; omega
  have hlen : pre.length ≤ a.1.length := by
    have := congrArg List.length hps; simp at this; omega
  obtain ⟨h1, h2, h3⟩ := inv pre hlen
  set s := pre.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
  have hw : a.1.length ≤ (enc a).length := by
    have e1 : (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := Pebble.enc_pair_len a
    have e2 := enc_bool_list a.1
    omega
  have hsz : Nat.size a.1.length ≤ a.1.length := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  have hp : ∀ p ∈ s.2, (enc p).length ≤ a.1.length := fun p hp =>
    (Pebble.enc_nat_len p).trans_le ((Nat.size_le_size (h2 p hp)).trans hsz)
  have hl := Pebble.enc_list_le Nat.bits s.2 a.1.length hp
  have e : (enc s).length = 2 * Nat.size s.1 + 1 + (encodeList Nat.bits s.2).length := by
    rw [Pebble.enc_pair_len, Pebble.enc_nat_len]; rfl
  have hs1 : Nat.size s.1 ≤ a.1.length := (Nat.size_le_size h1).trans hsz
  rw [e]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  set n := (enc a).length
  have : s.2.length * (2 * a.1.length + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end SP
end PPADSIS.SubexpSIS.Parse
end


/-! ## Part: C3_circ -/
section
/-! # Parsing and evaluating circuit descriptions in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

theorem pLen_enc (a : ℕ) (r : List Bool) : pLen (encNat a ++ r) = (encNat a).length := by
  rw [encNat_eq, pLen, pCnt_enc]; simp [encStr]; ring

theorem natVal_enc' (a : ℕ) (r : List Bool) : natVal (encNat a ++ r) = a := natVal_enc a r

theorem encNat_ne (a : ℕ) : encNat a ≠ [] := by simp [encNat]

/-- A gate as a triple `(tag, i, j)`. -/
def gRep : Gate → ℕ × ℕ × ℕ
  | .const b => (0, if b then 1 else 0, 0)
  | .not i => (1, i, 0)
  | .and i j => (2, i, j)
  | .or i j => (3, i, j)

def gTag (w : List Bool) : ℕ :=
  if w[0]?.getD false then (if w[1]?.getD false then 3 else 2) else (if w[1]?.getD false then 1 else 0)

def gTok (w : List Bool) : ℕ × ℕ × ℕ :=
  if gTag w = 0 then (0, if w[2]?.getD false then 1 else 0, 0)
  else (gTag w, natVal (w.drop 2), if gTag w = 1 then 0 else natVal (w.drop (2 + pLen (w.drop 2))))

def gLen (w : List Bool) : ℕ :=
  if gTag w = 0 then 3 else if gTag w = 1 then 2 + pLen (w.drop 2)
  else 2 + pLen (w.drop 2) + pLen (w.drop (2 + pLen (w.drop 2)))

theorem gate_tok (g : Gate) (r : List Bool) :
    gTok (g.enc ++ r) = gRep g ∧ gLen (g.enc ++ r) = g.enc.length := by
  cases g with
  | const b => cases b <;> simp [gTok, gLen, gTag, Gate.enc, gRep]
  | not i =>
    have e : (Gate.not i).enc ++ r = [false, true] ++ (encNat i ++ r) := by simp [Gate.enc]
    rw [e]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc']; ring
  | and i j =>
    have e : (Gate.and i j).enc ++ r = [true, false] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring
  | or i j =>
    have e : (Gate.or i j).enc ++ r = [true, true] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring

theorem gate_ne (g : Gate) : g.enc ≠ [] := by cases g <;> simp [Gate.enc]

/-- A parsed circuit: inputs, gates as triples, outputs. -/
abbrev CR := ℕ × List (ℕ × ℕ × ℕ) × List ℕ

def cRep (C : Circuit) : CR := (C.nIn, C.gates.map gRep, C.outs)

/-- Parse a circuit description at the front of `w`; also return the length read. -/
def parseC (w : List Bool) : CR × ℕ :=
  let p1 := pLen w
  let p2 := p1 + pLen (w.drop p1)
  let sg := seqPos gLen w p2 (natVal (w.drop p1))
  let p4 := sg.1 + pLen (w.drop sg.1)
  let so := seqPos pLen w p4 (natVal (w.drop sg.1))
  ((natVal w, sg.2.map (fun p => gTok (w.drop p)), so.2.map (fun p => natVal (w.drop p))), so.1)

theorem parseC_enc (C : Circuit) (r : List Bool) : parseC (C.enc ++ r) = (cRep C, C.enc.length) := by
  set ng := C.gates.length
  set gs := C.gates.map Gate.enc
  set os := C.outs.map encNat
  have hgs : C.gates.flatMap Gate.enc = gs.flatten := by simp [gs, List.flatMap]
  have hos : C.outs.flatMap encNat = os.flatten := by simp [os, List.flatMap]
  set w := C.enc ++ r with hw
  have hw1 : w = encNat C.nIn ++ (encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)))) := by
    simp [w, Circuit.enc, hgs, hos, ng]
  -- gate tokens
  have hG := seqPos_spec gLen gTok gs
    (by intro t ht r'; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht
        exact ⟨by rw [(gate_tok g r').1, ← (gate_tok g []).1, List.append_nil], (gate_tok g r').2⟩)
    (by intro t ht; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht; exact gate_ne g)
    (encNat C.nIn ++ encNat ng) (encNat C.outs.length ++ (os.flatten ++ r))
  have hO := seqPos_spec pLen natVal os
    (by intro t ht r'; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht
        exact ⟨by rw [natVal_enc', ← List.append_nil (encNat o), natVal_enc'], by rw [pLen_enc]⟩)
    (by intro t ht; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht; exact encNat_ne o)
    (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length) r
  simp only at hG hO
  have ew1 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)) = w := by
    rw [hw1]; simp
  have ew2 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length ++ os.flatten ++ r = w := by
    rw [hw1]; simp
  rw [ew1] at hG; rw [ew2] at hO
  have hgl : gs.length = ng := by simp [gs, ng]
  have hol : os.length = C.outs.length := by simp [os]
  rw [hgl] at hG; rw [hol] at hO
  -- the reads
  have d1 : pLen w = (encNat C.nIn).length := by rw [hw1, pLen_enc]
  have d1' : w.drop (encNat C.nIn).length = encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r))) := by
    rw [hw1, List.drop_left]
  have d2 : pLen (w.drop (encNat C.nIn).length) = (encNat ng).length := by rw [d1', pLen_enc]
  have v2 : natVal (w.drop (encNat C.nIn).length) = ng := by rw [d1', natVal_enc']
  have hp3 : (encNat C.nIn ++ encNat ng).length + gs.flatten.length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten).length := by simp only [List.length_append]
  have d3 : w.drop (encNat C.nIn ++ encNat ng ++ gs.flatten).length = encNat C.outs.length ++ (os.flatten ++ r) := by
    rw [← ew1, List.drop_left]
  have hp5 : (encNat C.nIn ++ encNat ng ++ gs.flatten).length + (encNat C.outs.length).length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length).length := by simp only [List.length_append]
  unfold parseC
  simp only [d1, d2, v2]
  rw [show (encNat C.nIn).length + (encNat ng).length = (encNat C.nIn ++ encNat ng).length by simp]
  rw [hG.1, hp3, d3, pLen_enc, natVal_enc', hp5, hO.1, hG.2, hO.2]
  simp only [cRep, gs, os, List.map_map, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hw1, natVal_enc']
  · apply List.map_congr_left; intro g _
    simp only [Function.comp]; rw [← (gate_tok g []).1, List.append_nil]
  · conv_rhs => rw [← List.map_id C.outs]
    apply List.map_congr_left; intro o _
    simp only [Function.comp, id]; rw [← List.append_nil (encNat o), natVal_enc']
  · simp [Circuit.enc, hgs, hos, gs, os, ng]; ring


/-! ### Polynomial time of the parser -/

section PC
variable {α : Type} [Coding α]

@[fun_prop] theorem gTag_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTag (w x)) := by
  unfold gTag; fun_prop

@[fun_prop] theorem gTok_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTok (w x)) := by
  unfold gTok
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

@[fun_prop] theorem gLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gLen (w x)) := by
  unfold gLen
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

theorem seqPos_c (tl : List Bool → ℕ) (htl : Poly tl) {w : α → List Bool} {p k : α → ℕ}
    (hw : Poly w) (hp : Poly p) (hk : Poly k) : Poly (fun x => seqPos tl (w x) (p x) (k x)) :=
  Poly.comp (f := fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) (seqPos_poly tl htl)
    (Poly.pair hw (Poly.pair hp hk))

end PC

def gStart (w : List Bool) : ℕ := pLen w + pLen (w.drop (pLen w))
def sgOf (w : List Bool) : ℕ × List ℕ := seqPos gLen w (gStart w) (natVal (w.drop (pLen w)))
def oStart (w : List Bool) : ℕ := (sgOf w).1 + pLen (w.drop (sgOf w).1)
def soOf (w : List Bool) : ℕ × List ℕ := seqPos pLen w (oStart w) (natVal (w.drop (sgOf w).1))

theorem parseC_eq (w : List Bool) : parseC w =
    ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)), (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1) :=
  rfl

theorem dropPL_poly : Poly (fun w : List Bool => w.drop (pLen w)) := drop_c Poly.identity (pLen_c Poly.identity)
theorem gStart_poly : Poly gStart := by
  unfold gStart; exact add_c (pLen_c Poly.identity) (pLen_c dropPL_poly)
theorem sgOf_poly : Poly sgOf := by
  unfold sgOf; exact seqPos_c gLen (gLen_c Poly.identity) Poly.identity gStart_poly (natVal_c dropPL_poly)
theorem dropSG_poly : Poly (fun w : List Bool => w.drop (sgOf w).1) :=
  drop_c Poly.identity (Poly.comp Poly.fst sgOf_poly)
theorem oStart_poly : Poly oStart := by
  unfold oStart; exact add_c (Poly.comp Poly.fst sgOf_poly) (pLen_c dropSG_poly)
theorem soOf_poly : Poly soOf := by
  unfold soOf; exact seqPos_c pLen (pLen_c Poly.identity) Poly.identity oStart_poly (natVal_c dropSG_poly)

theorem mapTok_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => gTok (a.1.drop p)) ?_ Poly.snd
  exact gTok_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

theorem mapNat_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => natVal (a.1.drop p)) ?_ Poly.snd
  exact natVal_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

attribute [irreducible] gStart sgOf oStart soOf

set_option maxHeartbeats 1000000 in
theorem mapG_poly : Poly (fun w : List Bool => (sgOf w).2.map (fun p => gTok (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p)))
    (g := fun w => (w, (sgOf w).2)) mapTok_poly (Poly.pair Poly.identity (Poly.comp Poly.snd sgOf_poly))

set_option maxHeartbeats 1000000 in
theorem mapO_poly : Poly (fun w : List Bool => (soOf w).2.map (fun p => natVal (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p)))
    (g := fun w => (w, (soOf w).2)) mapNat_poly (Poly.pair Poly.identity (Poly.comp Poly.snd soOf_poly))

set_option maxHeartbeats 1000000 in
theorem parseC_poly : Poly parseC := by
  have e : parseC = (fun w : List Bool => ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)),
      (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1)) := funext parseC_eq
  rw [e]
  exact Poly.pair (Poly.pair (natVal_c Poly.identity) (Poly.pair mapG_poly mapO_poly)) (Poly.comp Poly.fst soOf_poly)


/-! ### Evaluating a parsed circuit -/

def gVal (ws : List Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then decide (g.2.1 = 1)
  else if g.1 = 1 then !(ws[g.2.1]?.getD false)
  else if g.1 = 2 then (ws[g.2.1]?.getD false && ws[g.2.2]?.getD false)
  else (ws[g.2.1]?.getD false || ws[g.2.2]?.getD false)

def wires (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [gVal ws g]) x

def evalR (c : CR) (x : List Bool) : List Bool := c.2.2.map (fun o => (wires c.2.1 x)[o]?.getD false)

theorem gVal_rep (ws : List Bool) (g : Gate) : gVal ws (gRep g) = g.value ws := by
  cases g with
  | const b => cases b <;> simp [gVal, gRep, Gate.value]
  | not i => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | and i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | or i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]

theorem evalR_rep (C : Circuit) (x : List Bool) : evalR (cRep C) x = C.eval x := by
  unfold evalR cRep wires Circuit.eval
  simp only [List.foldl_map, gVal_rep, List.getD_eq_getElem?_getD]

theorem len_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    show _ ≤ (encodeList enc (x :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length; simp; omega

theorem wires_len (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : (wires gs x).length = x.length + gs.length := by
  unfold wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; ring

theorem gVal_poly : Poly (fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) := by
  unfold gVal; fun_prop

theorem wires_poly : Poly (fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) := by
  unfold wires
  refine FptBridge.poly_foldl (op := fun (_ : List (ℕ × ℕ × ℕ) × List Bool) ws g => ws ++ [gVal ws g])
    ?_ Poly.fst Poly.snd (Polynomial.C 3 * Polynomial.X) ?_
  · have := gVal_poly
    refine app_c (Poly.comp Poly.fst Poly.snd) (cons_c ?_ (const_c []))
    exact Poly.comp (f := fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) (g := fun p : (List (ℕ × ℕ × ℕ) × List Bool) × (List Bool × (ℕ × ℕ × ℕ)) => p.2) this Poly.snd
  · intro a pre suf hps
    have h1 := wires_len pre a.2
    unfold wires at h1
    rw [enc_bool_list, h1]
    have hp : pre.length ≤ a.1.length := by rw [hps]; simp
    have h2 := len_le_enc a.1
    have h3 := enc_bool_list a.2
    have h4 := Pebble.enc_pair_len a
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem evalR_poly : Poly (fun a : CR × List Bool => evalR a.1 a.2) := by
  unfold evalR
  have hw : Poly (fun a : CR × List Bool => wires a.1.2.1 a.2) :=
    Poly.comp (f := fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) wires_poly
      (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)) Poly.snd)
  exact Poly.list_map (f := fun (a : CR × List Bool) (o : ℕ) => (wires a.1.2.1 a.2)[o]?.getD false)
    (Poly.list_getD_comp false (Poly.comp hw Poly.fst) Poly.snd) (by fun_prop)


/-! ### Parsing an RSVL instance -/

/-- A parsed RSVL instance: `m`, `S`, `V`, `L`, `v0`. -/
abbrev IR := ℕ × CR × CR × ℕ × List Bool

def iRep (I : RSVLInstance) : IR := (I.m, cRep I.S, cRep I.V, I.L, I.v0)

def q1 (w : List Bool) : ℕ := pLen w
def q2 (w : List Bool) : ℕ := q1 w + (parseC (w.drop (q1 w))).2
def q3 (w : List Bool) : ℕ := q2 w + (parseC (w.drop (q2 w))).2
def q4 (w : List Bool) : ℕ := q3 w + pLen (w.drop (q3 w))

def parseI (w : List Bool) : IR :=
  (natVal w, (parseC (w.drop (q1 w))).1, (parseC (w.drop (q2 w))).1, natVal (w.drop (q3 w)), pBits (w.drop (q4 w)))

theorem parseI_enc (I : RSVLInstance) : parseI I.enc = iRep I := by
  have hw : I.enc = encNat I.m ++ (I.S.enc ++ (I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ [])))) := by
    simp [RSVLInstance.enc]
  have e1 : q1 I.enc = (encNat I.m).length := by unfold q1; rw [hw, pLen_enc]
  have d1 : I.enc.drop (q1 I.enc) = I.S.enc ++ (I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ []))) := by
    rw [e1, hw, List.drop_left]
  have e2 : q2 I.enc = (encNat I.m ++ I.S.enc).length := by
    unfold q2; rw [d1, parseC_enc, e1]; simp only [List.length_append]
  have d2 : I.enc.drop (q2 I.enc) = I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ [])) := by
    rw [e2, hw, ← List.append_assoc, List.drop_left]
  have e3 : q3 I.enc = (encNat I.m ++ I.S.enc ++ I.V.enc).length := by
    unfold q3; rw [d2, parseC_enc, e2]; simp only [List.length_append, Nat.add_assoc]
  have d3 : I.enc.drop (q3 I.enc) = encNat I.L ++ (encStr I.v0 ++ []) := by
    rw [e3, hw]; simp only [← List.append_assoc]; rw [List.append_assoc _ (encNat I.L), List.append_assoc _ (encNat I.L ++ _)]
    rw [List.drop_left]
  have e4 : q4 I.enc = (encNat I.m ++ I.S.enc ++ I.V.enc ++ encNat I.L).length := by
    unfold q4; rw [d3, pLen_enc, e3]; simp only [List.length_append, Nat.add_assoc]
  have d4 : I.enc.drop (q4 I.enc) = encStr I.v0 ++ [] := by
    rw [e4, hw]; simp only [← List.append_assoc]; rw [List.append_assoc _ (encStr I.v0), List.drop_left]
  unfold parseI iRep
  rw [d1, d2, d3, d4, parseC_enc, parseC_enc, natVal_enc', pBits_enc, hw, natVal_enc']

theorem q1_poly : Poly q1 := pLen_c Poly.identity
theorem q2_poly : Poly q2 := by
  unfold q2; exact add_c q1_poly (Poly.comp Poly.snd (Poly.comp parseC_poly (drop_c Poly.identity q1_poly)))
theorem q3_poly : Poly q3 := by
  unfold q3; exact add_c q2_poly (Poly.comp Poly.snd (Poly.comp parseC_poly (drop_c Poly.identity q2_poly)))
theorem q4_poly : Poly q4 := by
  unfold q4; exact add_c q3_poly (pLen_c (drop_c Poly.identity q3_poly))

attribute [irreducible] q1 q2 q3 q4

set_option maxHeartbeats 1000000 in
theorem parseI_poly : Poly parseI := by
  unfold parseI
  exact Poly.pair (natVal_c Poly.identity)
    (Poly.pair (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity q1_poly)))
      (Poly.pair (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity q2_poly)))
        (Poly.pair (natVal_c (drop_c Poly.identity q3_poly)) (pBits_c (drop_c Poly.identity q4_poly)))))

end PPADSIS.SubexpSIS.Parse
end


/-! ## Part: C3_vertex -/
section
/-! # Bit encoding of line vertices -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble

/-! ### Big-endian bits -/

theorem valBE_cons (b : Bool) (l : List Bool) : valBE (b :: l) = (if b then 1 else 0) * 2 ^ l.length + valBE l := by
  have key : ∀ (l : List Bool) (c : ℕ), l.foldl (fun acc b => 2 * acc + if b then 1 else 0) c =
      c * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
    intro l; induction l with
    | nil => intro c; simp
    | cons x l ih => intro c; simp only [List.foldl_cons]; rw [ih, ih (2 * 0 + _)]; split_ifs <;> simp [pow_succ] <;> ring
  unfold valBE; simp only [List.foldl_cons]; rw [key]; simp

theorem valBE_bitsBE : ∀ (w a : ℕ), valBE (bitsBE w a) = a % 2 ^ w
  | 0, a => by simp [bitsBE, valBE, Nat.mod_one]
  | w + 1, a => by
    rw [bitsBE, valBE_cons, valBE_bitsBE w a, length_bitsBE, Nat.pow_succ, Nat.mod_mul]
    have : a / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : a / 2 ^ w % 2 = 1
    · simp [h]; ring
    · have h0 : a / 2 ^ w % 2 = 0 := by omega
      simp [h, h0]
where length_bitsBE : ∀ w a, (bitsBE w a).length = w
  | 0, _ => rfl
  | w + 1, a => by simp [bitsBE, length_bitsBE w a]

theorem bitsBE_len (w a : ℕ) : (bitsBE w a).length = w := valBE_bitsBE.length_bitsBE w a

theorem bitsBE_eq : ∀ (w a : ℕ), bitsBE w a = (List.range w).reverse.map (fun t => (Nat.bits a)[t]?.getD false)
  | 0, a => rfl
  | w + 1, a => by
    rw [bitsBE, bitsBE_eq w a, List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl

/-! ### The layout -/

def wC (n : ℕ) : ℕ := 2 * n + 2
def wS (n : ℕ) : ℕ := 2 * n + 1
def nS (n : ℕ) : ℕ := 2 * n + 3
/-- Length of a vertex code. -/
def vLen (n : ℕ) : ℕ := wC n + nS n * wS n

abbrev V := Vtx (List Bool)

def slotEnc (n : ℕ) (y : V) (j : ℕ) : List Bool :=
  if j < y.2.length then true :: ((y.2.getD j ([], 0)).1 ++ bitsBE n (y.2.getD j ([], 0)).2)
  else List.replicate (wS n) false

def encV (n : ℕ) (y : V) : List Bool := bitsBE (wC n) y.1 ++ (List.range (nS n)).flatMap (slotEnc n y)

def slotAt (n : ℕ) (z : List Bool) (j : ℕ) : List Bool := (z.drop (wC n + j * wS n)).take (wS n)

def decV (n : ℕ) (z : List Bool) : V :=
  (valBE (z.take (wC n)),
    ((List.range (nS n)).filter (fun j => (slotAt n z j).head?.getD false)).map
      (fun j => ((slotAt n z j).tail.take n, valBE ((slotAt n z j).tail.drop n))))

/-- `y` fits the layout. -/
def Rep (n : ℕ) (y : V) : Prop :=
  y.1 < 2 ^ wC n ∧ y.2.length ≤ nS n ∧ ∀ p ∈ y.2, p.1.length = n ∧ p.2 < 2 ^ n

theorem slotEnc_len (n : ℕ) (y : V) (hy : Rep n y) (j : ℕ) : (slotEnc n y j).length = wS n := by
  unfold slotEnc
  split_ifs with h
  · have hm : y.2.getD j ([], 0) ∈ y.2 := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    have hl := (hy.2.2 _ hm).1
    simp only [List.length_cons, List.length_append, hl, bitsBE_len, wS]; ring
  · simp

theorem drop_app_len {β : Type} {A R : List β} {k : ℕ} (h : A.length = k) (i : ℕ) :
    (A ++ R).drop (k + i) = R.drop i := by subst h; simp [List.drop_append]
theorem take_app_len {β : Type} {A R : List β} {k : ℕ} (h : A.length = k) : (A ++ R).take k = A := by
  subst h; exact List.take_left

theorem block_get {β : Type} (B : ℕ) : ∀ (bs : List (List β)), (∀ b ∈ bs, b.length = B) →
    ∀ j (hj : j < bs.length), (bs.flatten.drop (j * B)).take B = bs[j]
  | [], _, j, hj => by simp at hj
  | b :: bs, hb, j, hj => by
    have hb0 := hb b (by simp)
    cases j with
    | zero => simp [← hb0]
    | succ j =>
      have ih := block_get B bs (fun b' h' => hb b' (by simp [h'])) j (by simpa using hj)
      rw [List.flatten_cons, show (j + 1) * B = b.length + j * B by rw [hb0]; ring, ← List.drop_drop,
        List.drop_left]
      simpa using ih

theorem encV_len (n : ℕ) (y : V) (hy : Rep n y) : (encV n y).length = vLen n := by
  unfold encV vLen
  rw [List.length_append, bitsBE_len, List.length_flatMap]
  rw [List.map_congr_left (fun j _ => slotEnc_len n y hy j)]
  simp [List.sum_replicate]

theorem slotAt_enc (n : ℕ) (y : V) (hy : Rep n y) (j : ℕ) (hj : j < nS n) :
    slotAt n (encV n y) j = slotEnc n y j := by
  unfold slotAt encV
  rw [drop_app_len (bitsBE_len _ _), List.flatMap_def]
  have := block_get (wS n) ((List.range (nS n)).map (slotEnc n y))
    (by intro b hb; simp only [List.mem_map] at hb; obtain ⟨j, -, rfl⟩ := hb; exact slotEnc_len n y hy j)
    j (by simpa using hj)
  rw [this]; simp

theorem range_filter_lt : ∀ (K a : ℕ), a ≤ K → (List.range K).filter (fun j => decide (j < a)) = List.range a
  | 0, a, h => by simp at h; subst h; simp
  | K + 1, a, h => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge K a with hK | hK
    · have ha : a = K + 1 := by omega
      subst ha
      rw [List.filter_eq_self.2 (by intro x hx; simp at hx; simp; omega)]
      simp [List.range_succ]
    · rw [range_filter_lt K a hK]; simp; omega

theorem decV_enc (n : ℕ) (y : V) (hy : Rep n y) : decV n (encV n y) = y := by
  obtain ⟨y1, ps⟩ := y
  obtain ⟨h1, h2, h3⟩ := hy
  have hy : Rep n (y1, ps) := ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  unfold decV
  have hc : (encV n (y1, ps)).take (wC n) = bitsBE (wC n) y1 := by
    unfold encV; rw [take_app_len (bitsBE_len _ _)]
  have hfilt : (List.range (nS n)).filter (fun j => (slotAt n (encV n (y1, ps)) j).head?.getD false) =
      List.range ps.length := by
    rw [← range_filter_lt (nS n) ps.length h2]
    apply List.filter_congr; intro j hj
    rw [slotAt_enc n _ hy j (List.mem_range.1 hj)]
    unfold slotEnc; split_ifs with h
    · simp [h]
    · simp only [wS, List.replicate_succ, List.head?_cons, Option.getD_some]; simp [h]
  rw [hc, valBE_bitsBE, Nat.mod_eq_of_lt h1, hfilt]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range]
  rw [slotAt_enc n _ hy j (by omega)]
  unfold slotEnc
  rw [if_pos (by simpa using hj)]
  have hgd : ps.getD j ([], 0) = ps[j] := by simp [List.getD_eq_getElem?_getD, hj]
  simp only [hgd, List.tail_cons]
  have hl := (h3 ps[j] (List.getElem_mem hj)).1
  have hi := (h3 ps[j] (List.getElem_mem hj)).2
  rw [take_app_len hl, show n = ps[j].1.length from hl.symm, List.drop_left, ← show n = ps[j].1.length from hl.symm,
    valBE_bitsBE, Nat.mod_eq_of_lt hi]


/-! ### Polynomial time of the vertex code (the width parameter is the length of a list) -/

theorem valBE_eq (l : List Bool) : valBE l = Word.value l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    unfold valBE at *; rw [List.foldl_append, ih]; simp [Word.value_append]; cases b <;> simp; ring

theorem valBE_poly : Poly valBE := by
  rw [show valBE = fun l => Word.value l.reverse from funext valBE_eq]
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ QMCNumericRuntime.parser_reverse_poly

section VP
variable {α : Type} [Coding α]

@[fun_prop] theorem valBE_c {l : α → List Bool} (hl : Poly l) : Poly (fun x => valBE (l x)) := Poly.comp valBE_poly hl

/-- A unary list of length `c₁ |u| + c₀`. -/
def uLin (c1 c0 : ℕ) (u : List Bool) : List Unit :=
  ((List.replicate c1 ()).flatMap (fun _ => u.map (fun _ => ()))) ++ List.replicate c0 ()

theorem uLin_len (c1 c0 : ℕ) (u : List Bool) : (uLin c1 c0 u).length = c1 * u.length + c0 := by
  simp [uLin, List.length_flatMap, List.sum_replicate]

theorem uLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) : Poly (fun x => uLin c1 c0 (u x)) := by
  unfold uLin
  refine app_c ?_ (const_c _)
  refine Poly.list_flatMap (f := fun x (_ : Unit) => (u x).map (fun _ => ())) ?_ (const_c _)
  exact Poly.list_map (f := fun (_ : α × Unit) (_ : Bool) => ()) (const_c ()) (Poly.comp hu Poly.fst)

variable [Inhabited α]

/-- `List.range` of a linear function of a list length. -/
theorem rangeLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.range (c1 * (u x).length + c0)) := by
  have e : (fun x => List.range (c1 * (u x).length + c0)) = fun x => List.range (uLin c1 c0 (u x)).length := by
    funext x; rw [uLin_len]
  rw [e]; exact range_c (uLin_c c1 c0 hu)

theorem bitsBE_c (c1 c0 : ℕ) {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (c1 * (u x).length + c0) (a x)) := by
  have e : (fun x => bitsBE (c1 * (u x).length + c0) (a x)) =
      fun x => (List.range (c1 * (u x).length + c0)).reverse.map (fun t => (Nat.bits (a x))[t]?.getD false) := by
    funext x; rw [bitsBE_eq]
  rw [e]
  refine Poly.list_map (f := fun x (t : ℕ) => (Nat.bits (a x))[t]?.getD false) ?_
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (rangeLin_c c1 c0 hu))
  exact Poly.list_getD_comp false (Poly.comp bits_poly (Poly.comp ha Poly.fst)) Poly.snd

theorem bitsBE1_c {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (u x).length (a x)) := by simpa using bitsBE_c 1 0 hu ha

theorem rep_c (c1 c0 : ℕ) (b : Bool) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.replicate (c1 * (u x).length + c0) b) := by
  have e : (fun x => List.replicate (c1 * (u x).length + c0) b) = fun x => (uLin c1 c0 (u x)).map (fun _ => b) := by
    funext x; rw [List.map_const', uLin_len]
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => b) (const_c b) (uLin_c c1 c0 hu)

theorem encV_c {u : α → List Bool} {y : α → V} (hu : Poly u) (hy : Poly y) :
    Poly (fun x => encV (u x).length (y x)) := by
  unfold encV wC nS slotEnc wS
  refine app_c (bitsBE_c 2 2 hu (Poly.comp Poly.fst hy)) ?_
  refine Poly.list_flatMap (f := fun x j => if j < (y x).2.length then true :: (((y x).2.getD j ([], 0)).1 ++
      bitsBE (u x).length ((y x).2.getD j ([], 0)).2) else List.replicate (2 * (u x).length + 1) false) ?_
    (rangeLin_c 2 3 hu)
  have hg : Poly (fun p : α × ℕ => (y p.1).2.getD p.2 ([], 0)) := by
    have : (fun p : α × ℕ => (y p.1).2.getD p.2 ([], 0)) = fun p => (y p.1).2[p.2]?.getD ([], 0) := by
      funext p; rw [List.getD_eq_getElem?_getD]
    rw [this]; exact Poly.list_getD_comp _ (Poly.comp Poly.snd (Poly.comp hy Poly.fst)) Poly.snd
  have hb : Poly (fun p : α × ℕ => bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) :=
    bitsBE1_c (Poly.comp hu Poly.fst) (Poly.comp Poly.snd hg)
  have hr : Poly (fun p : α × ℕ => List.replicate (2 * (u p.1).length + 1) false) := rep_c 2 1 false (Poly.comp hu Poly.fst)
  have : (fun p : α × ℕ => if p.2 < (y p.1).2.length then true :: (((y p.1).2.getD p.2 ([], 0)).1 ++
      bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) else List.replicate (2 * (u p.1).length + 1) false) =
      fun p => if decide (p.2 < (y p.1).2.length) then true :: (((y p.1).2.getD p.2 ([], 0)).1 ++
      bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) else List.replicate (2 * (u p.1).length + 1) false := by
    funext p; simp
  rw [this]
  refine Poly.ite (by fun_prop) (cons_c (const_c true) (app_c (Poly.comp Poly.fst hg) hb)) hr

theorem slotAt_c {u : α → List Bool} {z : α → List Bool} {k : α → ℕ} (hu : Poly u) (hz : Poly z) (hk : Poly k) :
    Poly (fun x => slotAt (u x).length (z x) (k x)) := by
  unfold slotAt wC wS
  have hn : Poly (fun x => (u x).length) := len_c hu
  exact take_c (drop_c hz (add_c (add_c (mul_c (const_c 2) hn) (const_c 2)) (mul_c hk (add_c (mul_c (const_c 2) hn) (const_c 1)))))
    (add_c (mul_c (const_c 2) hn) (const_c 1))

theorem decV_c {u : α → List Bool} {z : α → List Bool} (hu : Poly u) (hz : Poly z) :
    Poly (fun x => decV (u x).length (z x)) := by
  unfold decV
  have hn : Poly (fun x => (u x).length) := len_c hu
  refine Poly.pair (valBE_c (take_c hz (by unfold wC; exact add_c (mul_c (const_c 2) hn) (const_c 2)))) ?_
  have hs : Poly (fun p : α × ℕ => slotAt (u p.1).length (z p.1) p.2) :=
    slotAt_c (Poly.comp hu Poly.fst) (Poly.comp hz Poly.fst) Poly.snd
  have hf : Poly (fun x => (List.range (nS (u x).length)).filter (fun j => (slotAt (u x).length (z x) j).head?.getD false)) := by
    refine Poly.list_filter (f := fun x j => (slotAt (u x).length (z x) j).head?.getD false) ?_ ?_
    · exact Poly.list_head_comp false hs
    · unfold nS; exact rangeLin_c 2 3 hu
  refine Poly.list_map (f := fun x j => ((slotAt (u x).length (z x) j).tail.take (u x).length,
    valBE ((slotAt (u x).length (z x) j).tail.drop (u x).length))) ?_ hf
  have ht : Poly (fun p : α × ℕ => (slotAt (u p.1).length (z p.1) p.2).tail) := tail_c hs
  have hn' : Poly (fun p : α × ℕ => (u p.1).length) := len_c (Poly.comp hu Poly.fst)
  exact Poly.pair (take_c ht hn') (valBE_c (drop_c ht hn'))

end VP
end PPADSIS.SubexpSIS.Parse
end


/-! ## Part: C3_line -/
section
/-! # The Bennett line, computably -/

namespace PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting a configuration -/

def ins (x : ℕ) (l : List ℕ) : List ℕ := l.filter (fun y => decide (y < x)) ++ x :: l.filter (fun y => decide (x < y))
def srt (c : List ℕ) : List ℕ := c.foldl (fun l x => ins x l) []

theorem ins_spec (x : ℕ) (l : List ℕ) (h : l.Pairwise (· < ·)) :
    (ins x l).Pairwise (· < ·) ∧ ∀ y, y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  unfold ins
  refine ⟨?_, fun y => ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨h.filter _, ⟨fun a ha => by simp at ha; exact ha.2, h.filter _⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with rfl | hb
    · exact ha.2
    · exact ha.2.trans hb.2
  · simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | h | h) <;> tauto
    · rintro (h | h)
      · tauto
      · rcases lt_trichotomy y x with hy | hy | hy <;> tauto

theorem srt_spec (c : List ℕ) : (srt c).Pairwise (· < ·) ∧ ∀ y, y ∈ srt c ↔ y ∈ c := by
  have key : ∀ (c : List ℕ) (l : List ℕ), l.Pairwise (· < ·) →
      (c.foldl (fun l x => ins x l) l).Pairwise (· < ·) ∧
        ∀ y, y ∈ c.foldl (fun l x => ins x l) l ↔ y ∈ c ∨ y ∈ l := by
    intro c
    induction c with
    | nil => intro l h; simpa using h
    | cons x c ih =>
      intro l h
      obtain ⟨h1, h2⟩ := ins_spec x l h
      obtain ⟨h3, h4⟩ := ih (ins x l) h1
      refine ⟨h3, fun y => ?_⟩
      simp only [List.foldl_cons, h4, h2, List.mem_cons]; tauto
  obtain ⟨h1, h2⟩ := key c [] List.Pairwise.nil
  unfold srt; exact ⟨h1, fun y => by simpa using h2 y⟩

theorem sort_eq_srt (c : List ℕ) : (c.toFinset).sort (· ≤ ·) = srt c := by
  obtain ⟨h1, h2⟩ := srt_spec c
  have hn : (srt c).Nodup := h1.imp ne_of_lt
  have ht : (srt c).toFinset = c.toFinset := by ext y; simp [h2]
  rw [← ht]
  exact (List.toFinset_sort (r := (· ≤ ·)) hn).2 (h1.imp le_of_lt)

/-- The sorted index set of step `k`. -/
def sI (L k : ℕ) : List ℕ := srt (cfgIt L k)

theorem I_eq {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    (bennett S V v0 L).I k = (cfgIt L k).toFinset := by
  rw [cfgIt_eq]; exact (bennett_I S V v0 L k).1

theorem sort_I {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    ((bennett S V v0 L).I k).sort (· ≤ ·) = sI L k := by
  rw [I_eq, sort_eq_srt]; rfl

/-! ### The number of steps -/

def tern (n : ℕ) : ℕ := (Nat.bits n).foldr (fun b acc => (if b then 1 else 0) + 3 * acc) 0

theorem tern_bit (b : Bool) (n : ℕ) : tern (Nat.bit b n) = (if b then 1 else 0) + 3 * tern n := by
  by_cases h : n = 0 → b = true
  · unfold tern; rw [Nat.bits_append_bit n b h]; rfl
  · push Not at h; obtain ⟨rfl, hb⟩ := h; simp at hb; subst hb; simp [tern]

theorem tern_pow_add : ∀ (d r : ℕ), r < 2 ^ d → tern (2 ^ d + r) = 3 ^ d + tern r
  | 0, r, h => by
    have : r = 0 := by simpa using h
    subst this; simp [tern]
  | d + 1, r, h => by
    have e1 : 2 ^ (d + 1) + r = Nat.bit (decide (r % 2 = 1)) (2 ^ d + r / 2) := by
      rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h', pow_succ] <;> omega
    have e2 : r = Nat.bit (decide (r % 2 = 1)) (r / 2) := by
      rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h'] <;> omega
    rw [e1, tern_bit, tern_pow_add d (r / 2) (by rw [pow_succ] at h; omega)]
    conv_rhs => rw [e2, tern_bit]
    ring

theorem sched_len : ∀ (L a : ℕ), (sched a L).length = tern L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp [tern]
  rw [sched, dif_neg hL, List.length_append, length_up, ih _ (by
    have := Nat.pow_log_le_self 2 hL; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega)]
  have h1 := Nat.pow_log_le_self 2 hL
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  have := tern_pow_add (Nat.log 2 L) (L - 2 ^ Nat.log 2 L) (by rw [pow_succ] at h2; omega)
  rw [show 2 ^ Nat.log 2 L + (L - 2 ^ Nat.log 2 L) = L by omega] at this
  rw [this]

theorem T_eq {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) :
    (bennett S V v0 L).T = tern L + 1 := by
  simp only [bennett]; rw [sched_len]


/-! ### Computable successor, predecessor and meter -/

def memB (x : ℕ) (l : List ℕ) : Bool := !(l.filter (fun y => decide (y = x))).isEmpty
def eqN (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && ((a.zip b).filter (fun p => !decide (p.1 = p.2))).isEmpty

section M
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

def allV (c : List (List Bool × ℕ)) : Bool := (c.filter (fun p => !Vf p.1 p.2)).isEmpty
def validC (y : V) : Bool := decide (y.1 ≤ tern L + 1) && eqN (y.2.map Prod.snd) (sI L y.1) && allV Vf y.2
def lookC (c : List (List Bool × ℕ)) (i : ℕ) : List Bool :=
  ((c.filter (fun p => decide (p.2 = i))).map Prod.fst).head?.getD v0
def transC (A B : List ℕ) (c : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  B.map (fun i => (if memB i A then lookC v0 c i else Sf (lookC v0 c (i - 1)), i))
def succC (y : V) : V :=
  if validC Vf L y && decide (y.1 < tern L + 1) then (y.1 + 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 + 1)) y.2) else y
def predC (y : V) : V :=
  if validC Vf L y && decide (0 < y.1) then (y.1 - 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 - 1)) y.2) else y
def meterC (y : V) : ℕ := if validC Vf L y then y.1 + 1 else 0

end M

theorem memB_iff (x : ℕ) (l : List ℕ) : memB x l = true ↔ x ∈ l := by
  unfold memB; simp [List.isEmpty_iff, List.filter_eq_nil_iff]

theorem eqN_iff (a b : List ℕ) : eqN a b = true ↔ a = b := by
  unfold eqN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not]
  constructor
  · rintro ⟨hl, hz⟩
    apply List.ext_getElem hl
    intro i h1 h2
    exact hz (a[i], b[i]) (by rw [List.mem_iff_getElem]; exact ⟨i, by simp [h1, h2], by simp⟩)
  · rintro rfl
    refine ⟨rfl, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp

theorem lookC_eq (v0 : List Bool) (c : List (List Bool × ℕ)) (i : ℕ) : lookC v0 c i = lookup v0 c i := by
  unfold lookC lookup
  rw [← List.head?_filter, List.head?_map]

section C
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

theorem validC_iff (y : V) : validC Vf L y = true ↔ (bennett Sf Vf v0 L).Valid y := by
  unfold validC allV Data.Valid
  rw [T_eq, sort_I]
  simp only [Bool.and_eq_true, decide_eq_true_eq, eqN_iff, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false]
  simp only [bennett]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun p hp => by simpa using h3 p hp⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun p hp => by simpa using h3 p hp⟩

theorem transC_eq (k k' : ℕ) (c : List (List Bool × ℕ)) :
    transC Sf v0 (cfgIt L k) (sI L k') c = Pebble.trans Sf v0 ((bennett Sf Vf v0 L).I k) ((bennett Sf Vf v0 L).I k') c := by
  unfold transC Pebble.trans
  rw [sort_I]
  apply List.map_congr_left
  intro i _
  rw [I_eq Sf Vf v0 L k]
  simp only [lookC_eq]
  congr 1
  by_cases h : i ∈ cfgIt L k
  · rw [if_pos ((memB_iff _ _).2 h), if_pos (List.mem_toFinset.2 h)]
  · rw [if_neg (fun h' => h ((memB_iff _ _).1 h')), if_neg (fun h' => h (List.mem_toFinset.1 h'))]

theorem succC_eq (y : V) : succC Sf Vf v0 L y = (bennett Sf Vf v0 L).succ y := by
  unfold succC Data.succ
  have hv := validC_iff Sf Vf v0 L y
  have hT := T_eq Sf Vf v0 L
  by_cases h : (bennett Sf Vf v0 L).Valid y ∧ y.1 < (bennett Sf Vf v0 L).T
  · rw [if_pos h, if_pos (by simp [hv.2 h.1, ← hT, h.2]), transC_eq Sf Vf]; rfl
  · rw [if_neg h, if_neg]
    intro h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h ⟨hv.1 h'.1, hT ▸ h'.2⟩

theorem predC_eq (y : V) : predC Sf Vf v0 L y = (bennett Sf Vf v0 L).pred y := by
  unfold predC Data.pred
  have hv := validC_iff Sf Vf v0 L y
  by_cases h : (bennett Sf Vf v0 L).Valid y ∧ 0 < y.1
  · rw [if_pos h, if_pos (by simp [hv.2 h.1, h.2]), transC_eq Sf Vf]; rfl
  · rw [if_neg h, if_neg]
    intro h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h ⟨hv.1 h'.1, h'.2⟩

theorem meterC_eq (y : V) : meterC Vf L y = (bennett Sf Vf v0 L).meter y := by
  unfold meterC Data.meter
  have hv := validC_iff Sf Vf v0 L y
  by_cases h : (bennett Sf Vf v0 L).Valid y
  · rw [if_pos h, if_pos (hv.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hv.1 h'))]

end C
end PPADSIS.SubexpSIS.Line
end


/-! ## Part: C3_linepoly -/
section
/-! # The computable line maps are polynomial-time -/

namespace PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting -/

theorem srt_fold (pre : List ℕ) : (pre.foldl (fun l x => ins x l) []).Pairwise (· < ·) ∧
    ∀ y ∈ pre.foldl (fun l x => ins x l) [], y ∈ pre := by
  have := srt_spec pre
  exact ⟨this.1, fun y hy => (this.2 y).1 hy⟩

theorem enc_mem_le {β : Type} [Coding β] {l : List β} {x : β} (h : x ∈ l) : (enc x).length ≤ (enc l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    show _ ≤ (encodeList enc (y :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem ins_poly : Poly (fun p : List ℕ × (List ℕ × ℕ) => ins p.2.2 p.2.1) := by
  unfold ins
  refine app_c ?_ (cons_c (by fun_prop) ?_)
  · exact Poly.list_filter (f := fun (p : List ℕ × (List ℕ × ℕ)) (y : ℕ) => decide (y < p.2.2)) (by fun_prop) (by fun_prop)
  · exact Poly.list_filter (f := fun (p : List ℕ × (List ℕ × ℕ)) (y : ℕ) => decide (p.2.2 < y)) (by fun_prop) (by fun_prop)

theorem srt_poly : Poly srt := by
  unfold srt
  refine FptBridge.poly_foldl (op := fun (_ : List ℕ) l x => ins x l) ins_poly Poly.identity (const_c [])
    (2 * Polynomial.X ^ 2 + Polynomial.X) ?_
  intro c pre suf hps
  obtain ⟨h1, h2⟩ := srt_fold pre
  set s := pre.foldl (fun l x => ins x l) []
  have hsub : ∀ y ∈ s, y ∈ c := fun y hy => by have := h2 y hy; rw [show c = pre ++ suf from hps]; simp [this]
  have hn : s.Nodup := h1.imp ne_of_lt
  have hlen : s.length ≤ c.length := by
    rw [← List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_card (fun y hy => List.mem_toFinset.2 (hsub y (List.mem_toFinset.1 hy)))).trans
      (List.toFinset_card_le c)
  have hel : ∀ y ∈ s, (enc y).length ≤ (enc c).length := fun y hy => enc_mem_le (hsub y hy)
  have hb := Pebble.enc_list_le Nat.bits s (enc c).length hel
  have hc := len_le_enc c
  change (encodeList Nat.bits s).length ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have : s.length * (2 * (enc c).length + 1) ≤ (enc c).length * (2 * (enc c).length + 1) :=
    Nat.mul_le_mul_right _ (hlen.trans hc)
  nlinarith

/-! ### The step count -/

theorem tern_eq (n : ℕ) : tern n = (Nat.bits n).reverse.foldl (fun acc b => (if b then 1 else 0) + 3 * acc) 0 := by
  unfold tern; rw [List.foldl_reverse]

theorem tern_poly : Poly tern := by
  rw [show tern = fun n => (Nat.bits n).reverse.foldl (fun acc b => (if b then 1 else 0) + 3 * acc) 0 from funext tern_eq]
  refine FptBridge.poly_foldl_grow (op := fun (_ : ℕ) (acc : ℕ) (b : Bool) => (if b then 1 else 0) + 3 * acc)
    (by fun_prop) (Poly.comp QMCNumericRuntime.parser_reverse_poly bits_poly) (const_c 0) 0 (Polynomial.C 3) ?_
  intro a g b
  change (Nat.bits _).length ≤ (Nat.bits g).length + 0 * _ + Polynomial.eval _ (Polynomial.C 3)
  rw [Pebble.bits_len, Pebble.bits_len, Polynomial.eval_C, Nat.zero_mul, Nat.add_zero, Nat.size_le]
  have := Nat.lt_size_self g
  calc (if b then 1 else 0) + 3 * g < 8 * 2 ^ Nat.size g := by split_ifs <;> omega
    _ = 2 ^ (Nat.size g + 3) := by ring

/-! ### Building blocks -/

attribute [local irreducible] cfgIt srt tern evalR

section B
variable {α : Type} [Coding α] [Inhabited α]

theorem memB_c {x : α → ℕ} {l : α → List ℕ} (hx : Poly x) (hl : Poly l) : Poly (fun a => memB (x a) (l a)) := by
  unfold memB
  exact Poly.comp Poly.bool_not (Poly.comp Poly.list_empty
    (Poly.list_filter (f := fun a (y : ℕ) => decide (y = x a)) (by fun_prop) hl))

theorem eqN_c {u v : α → List ℕ} (hu : Poly u) (hv : Poly v) : Poly (fun a => eqN (u a) (v a)) := by
  unfold eqN
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c hu) (len_c hv)) ?_)
  exact Poly.comp Poly.list_empty (Poly.list_filter (f := fun (_ : α) (p : ℕ × ℕ) => !decide (p.1 = p.2)) (by fun_prop)
    (Poly.comp Poly.list_zip (Poly.pair hu hv)))

theorem cfgIt_c {L k : α → ℕ} (hL : Poly L) (hk : Poly k) : Poly (fun a => cfgIt (L a) (k a)) :=
  Poly.comp (f := fun x : ℕ × ℕ => cfgIt x.1 x.2) cfgIt_poly (Poly.pair hL hk)

theorem sI_c {L k : α → ℕ} (hL : Poly L) (hk : Poly k) : Poly (fun a => sI (L a) (k a)) := by
  unfold sI; exact Poly.comp srt_poly (cfgIt_c hL hk)

theorem tern_c {L : α → ℕ} (hL : Poly L) : Poly (fun a => tern (L a)) := Poly.comp tern_poly hL

theorem evalR_c {c : α → CR} {x : α → List Bool} (hc : Poly c) (hx : Poly x) : Poly (fun a => evalR (c a) (x a)) :=
  Poly.comp (f := fun a : CR × List Bool => evalR a.1 a.2) evalR_poly (Poly.pair hc hx)

theorem lookC_c {v0 : α → List Bool} {c : α → List (List Bool × ℕ)} {i : α → ℕ} (hv : Poly v0) (hc : Poly c)
    (hi : Poly i) : Poly (fun a => lookC (v0 a) (c a) (i a)) := by
  unfold lookC
  have hf : Poly (fun a => (c a).filter (fun p => decide (p.2 = i a))) :=
    Poly.list_filter (f := fun a (p : List Bool × ℕ) => decide (p.2 = i a)) (by fun_prop) hc
  have hm : Poly (fun a => ((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst) :=
    Poly.list_map (f := fun (_ : α) (p : List Bool × ℕ) => p.1) (by fun_prop) hf
  -- `head?.getD d` with a varying default
  have e : (fun a => (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).head?.getD (v0 a)) =
      fun a => if (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).isEmpty then v0 a
        else (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).head?.getD [] := by
    funext a; cases ((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst <;> simp
  rw [e]
  exact Poly.ite (Poly.comp Poly.list_empty hm) hv (Poly.list_head_comp [] hm)

/-- The verifier of a parsed instance: `V(v, i) = 1` with `i` written in `|v0|` bits. -/
def acc1 (o : List Bool) : Bool := decide (o.length = 1) && o.head?.getD false
def vF (ir : IR) (v : List Bool) (i : ℕ) : Bool := acc1 (evalR ir.2.2.1 (v ++ bitsBE ir.2.2.2.2.length i))

theorem acc1_iff (o : List Bool) : acc1 o = true ↔ o = [true] := by
  unfold acc1
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    match o, h1 with
    | [b], _ => simp at h2; simp [h2]
  · rintro rfl; rfl

theorem vF_c {ir : α → IR} {v : α → List Bool} {i : α → ℕ} (hir : Poly ir) (hv : Poly v) (hi : Poly i) :
    Poly (fun a => vF (ir a) (v a) (i a)) := by
  unfold vF acc1
  have ho : Poly (fun a => evalR (ir a).2.2.1 (v a ++ bitsBE (ir a).2.2.2.2.length (i a))) :=
    evalR_c (by fun_prop) (app_c hv (bitsBE1_c (by fun_prop) hi))
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c ho) (const_c 1)) (Poly.list_head_comp false ho))

end B


/-! ### The maps of a parsed instance -/

def sF (ir : IR) : List Bool → List Bool := evalR ir.2.1
def succP (a : IR × V) : V := succC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def predP (a : IR × V) : V := predC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def meterP (a : IR × V) : ℕ := meterC (vF a.1) a.1.2.2.2.1 a.2

section Q
variable {α : Type} [Coding α] [Inhabited α]

theorem allV_c {ir : α → IR} {c : α → List (List Bool × ℕ)} (hir : Poly ir) (hc : Poly c) :
    Poly (fun a => allV (vF (ir a)) (c a)) := by
  unfold allV
  refine Poly.comp Poly.list_empty (Poly.list_filter (f := fun a (p : List Bool × ℕ) => !vF (ir a) p.1 p.2) ?_ hc)
  exact Poly.comp Poly.bool_not (vF_c (Poly.comp hir Poly.fst) (by fun_prop) (by fun_prop))

theorem validC_c {ir : α → IR} {y : α → V} (hir : Poly ir) (hy : Poly y) :
    Poly (fun a => validC (vF (ir a)) (ir a).2.2.2.1 (y a)) := by
  unfold validC
  have hL : Poly (fun a => (ir a).2.2.2.1) := by fun_prop
  have hk : Poly (fun a => (y a).1) := by fun_prop
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.comp Poly.bool_and (Poly.pair ?_ ?_)) (allV_c hir (by fun_prop)))
  · exact Poly.nat_le_comp hk (add_c (tern_c hL) (const_c 1))
  · exact eqN_c (Poly.list_map (f := fun (_ : α) (p : List Bool × ℕ) => p.2) (by fun_prop) (by fun_prop)) (sI_c hL hk)

theorem transC_c {ir : α → IR} {A B : α → List ℕ} {c : α → List (List Bool × ℕ)} (hir : Poly ir) (hA : Poly A)
    (hB : Poly B) (hc : Poly c) :
    Poly (fun a => transC (sF (ir a)) (ir a).2.2.2.2 (A a) (B a) (c a)) := by
  unfold transC sF
  refine Poly.list_map (f := fun a (i : ℕ) => (if memB i (A a) then lookC (ir a).2.2.2.2 (c a) i
    else evalR (ir a).2.1 (lookC (ir a).2.2.2.2 (c a) (i - 1)), i)) ?_ hB
  have hv : Poly (fun p : α × ℕ => (ir p.1).2.2.2.2) := by fun_prop
  have hc' : Poly (fun p : α × ℕ => c p.1) := Poly.comp hc Poly.fst
  refine Poly.pair (Poly.ite (memB_c Poly.snd (Poly.comp hA Poly.fst)) (lookC_c hv hc' Poly.snd) ?_) Poly.snd
  exact evalR_c (by fun_prop) (lookC_c hv hc' (by fun_prop))

end Q

attribute [local irreducible] sI validC transC

theorem succP_poly : Poly succP := by
  unfold succP succC
  have hv := validC_c (Poly.fst (α := IR) (β := V)) Poly.snd
  have ht := transC_c (ir := fun a : IR × V => a.1) (A := fun a : IR × V => cfgIt a.1.2.2.2.1 a.2.1)
    (B := fun a : IR × V => sI a.1.2.2.2.1 (a.2.1 + 1)) (c := fun a : IR × V => a.2.2) Poly.fst
    (cfgIt_c (by fun_prop) (by fun_prop)) (sI_c (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair hv (Poly.nat_lt_comp (by fun_prop)
    (add_c (tern_c (by fun_prop)) (const_c 1))))) (Poly.pair (by fun_prop) ht) Poly.snd

theorem predP_poly : Poly predP := by
  unfold predP predC
  have hv := validC_c (Poly.fst (α := IR) (β := V)) Poly.snd
  have ht := transC_c (ir := fun a : IR × V => a.1) (A := fun a : IR × V => cfgIt a.1.2.2.2.1 a.2.1)
    (B := fun a : IR × V => sI a.1.2.2.2.1 (a.2.1 - 1)) (c := fun a : IR × V => a.2.2) Poly.fst
    (cfgIt_c (by fun_prop) (by fun_prop)) (sI_c (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair hv (Poly.nat_lt_comp (const_c 0) (by fun_prop))))
    (Poly.pair (by fun_prop) ht) Poly.snd

theorem meterP_poly : Poly meterP := by
  unfold meterP meterC
  exact Poly.ite (validC_c (Poly.fst (α := IR) (β := V)) Poly.snd) (by fun_prop) (const_c 0)

end PPADSIS.SubexpSIS.Line
end


/-! ## Part: C3_transfer -/
section
/-! # Transferring the abstract line to bit strings -/

namespace PPADSIS.SubexpSIS.Transfer
open PPADSIS.SubexpSIS.Pebble

section T
variable {Y : Type} (D : Data Y) (e : Vtx Y → List Bool) (d : List Bool → Vtx Y) (Rep : Vtx Y → Prop) (N : ℕ)

/-- A canonical code: the right length, and re-encoding its decoding gives it back. -/
def Canon (z : List Bool) : Prop := z.length = N ∧ e (d z) = z

open Classical in
noncomputable def Sb (z : List Bool) : List Bool := if Canon e d N z then e (D.succ (d z)) else z
open Classical in
noncomputable def Pb (z : List Bool) : List Bool := if Canon e d N z then e (D.pred (d z)) else z
open Classical in
noncomputable def Mb (z : List Bool) : ℕ := if Canon e d N z then D.meter (d z) else 0

/-- The EOML solution predicate on bit strings. -/
def IsSolB (S P : List Bool → List Bool) (M : List Bool → ℕ) (v0 : List Bool) (z : List Bool) : Prop :=
  z.length = N ∧
  ((P (S z) ≠ z ∨ (S (P z) ≠ z ∧ z ≠ v0)) ∨ (z ≠ v0 ∧ M z = 1) ∨
   ((0 < M z ∧ (M (S z) : ℤ) - M z ≠ 1) ∨ (1 < M z ∧ (M z : ℤ) - M (P z) ≠ 1)))

variable (hde : ∀ y, Rep y → d (e y) = y) (hlen : ∀ y, Rep y → (e y).length = N)
  (hrep : ∀ z, z.length = N → Rep (d z)) (hs : ∀ y, Rep y → Rep (D.succ y)) (hp : ∀ y, Rep y → Rep (D.pred y))
include hde hlen

theorem canon_e (y : Vtx Y) (hy : Rep y) : Canon e d N (e y) := ⟨hlen y hy, by rw [hde y hy]⟩

include hrep hs hp

theorem transfer (z : List Bool) (h : IsSolB N (Sb D e d N) (Pb D e d N) (Mb D e d N) (e D.y0) z) : D.IsSol (d z) := by
  obtain ⟨hz, hsol⟩ := h
  by_cases hc : Canon e d N z
  · set y := d z
    have hy : Rep y := hrep z hz
    have hS : Sb D e d N z = e (D.succ y) := by unfold Sb; rw [if_pos hc]
    have hP : Pb D e d N z = e (D.pred y) := by unfold Pb; rw [if_pos hc]
    have hM : Mb D e d N z = D.meter y := by unfold Mb; rw [if_pos hc]
    have hSc := canon_e e d Rep N hde hlen _ (hs y hy)
    have hPc := canon_e e d Rep N hde hlen _ (hp y hy)
    have hMS : Mb D e d N (Sb D e d N z) = D.meter (D.succ y) := by
      unfold Mb; rw [hS, if_pos hSc, hde _ (hs y hy)]
    have hMP : Mb D e d N (Pb D e d N z) = D.meter (D.pred y) := by
      unfold Mb; rw [hP, if_pos hPc, hde _ (hp y hy)]
    have hPS : Pb D e d N (Sb D e d N z) = e (D.pred (D.succ y)) := by
      unfold Pb; rw [hS, if_pos hSc, hde _ (hs y hy)]
    have hSP : Sb D e d N (Pb D e d N z) = e (D.succ (D.pred y)) := by
      unfold Sb; rw [hP, if_pos hPc, hde _ (hp y hy)]
    have hz' : z = e y := hc.2.symm
    have hne : z ≠ e D.y0 → y ≠ D.y0 := fun h h' => h (by rw [hz', h'])
    rw [hPS, hSP, hM, hMS, hMP] at hsol
    unfold Data.IsSol
    rcases hsol with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩ | (h1 | h1)
    · left; left; intro h'; exact h1 (by rw [h', hz'])
    · left; right; exact ⟨fun h' => h1 (by rw [h', hz']), hne h2⟩
    · right; left; exact ⟨hne h1, h2⟩
    · right; right; left; exact h1
    · right; right; right; exact h1
  · have hS : Sb D e d N z = z := by unfold Sb; rw [if_neg hc]
    have hP : Pb D e d N z = z := by unfold Pb; rw [if_neg hc]
    have hM : Mb D e d N z = 0 := by unfold Mb; rw [if_neg hc]
    simp only [hS, hP, hM] at hsol
    rcases hsol with (h1 | ⟨h1, -⟩) | ⟨-, h1⟩ | (⟨h1, -⟩ | ⟨h1, -⟩)
    all_goals first | exact absurd rfl h1 | omega | simp at h1

/-- The bit-level guarantee, from the abstract one. -/
theorem guarantee_b (h0 : Rep D.y0) (hg : D.pred D.y0 = D.y0 ∧ D.y0 ≠ D.succ D.y0 ∧ D.meter D.y0 = 1) :
    Pb D e d N (e D.y0) = e D.y0 ∧ e D.y0 ≠ Sb D e d N (e D.y0) ∧ Mb D e d N (e D.y0) = 1 := by
  have hc := canon_e e d Rep N hde hlen _ h0
  refine ⟨?_, ?_, ?_⟩
  · unfold Pb; rw [if_pos hc, hde _ h0, hg.1]
  · unfold Sb; rw [if_pos hc, hde _ h0]
    intro h'
    apply hg.2.1
    have := congrArg d h'
    rwa [hde _ h0, hde _ (hs _ h0)] at this
  · unfold Mb; rw [if_pos hc, hde _ h0, hg.2.2]

end T
end PPADSIS.SubexpSIS.Transfer
end


/-! ## Part: C3_concrete -/
section
/-! # The line of an RSVL instance on bit strings -/

namespace PPADSIS.SubexpSIS.Concrete
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary

/-- `V(v, i) = 1`, as a Boolean. -/
def accB (I : RSVLInstance) (v : List Bool) (i : ℕ) : Bool := decide (I.V.eval (v ++ bitsBE I.m i) = [true])

theorem accB_iff (I : RSVLInstance) (v : List Bool) (i : ℕ) : accB I v i = true ↔ I.accepts v i := by
  simp [accB, RSVLInstance.accepts]

/-- The abstract Bennett line of an RSVL instance. -/
noncomputable def DI (I : RSVLInstance) : Data (List Bool) :=
  bennett I.S.eval (accB I) I.v0 I.L

theorem valBE_lt (l : List Bool) : valBE l < 2 ^ l.length := by
  rw [valBE_eq, ← List.length_reverse]; exact Word.value_lt _

theorem decV_rep (n : ℕ) (z : List Bool) (hz : z.length = vLen n) : Rep n (decV n z) := by
  unfold decV
  refine ⟨?_, ?_, ?_⟩
  · refine (valBE_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp
  · simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro p hp
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hp
    have hs : (slotAt n z j).length = wS n := by
      unfold slotAt
      simp only [List.length_take, List.length_drop, hz]
      have : wC n + j * wS n + wS n ≤ vLen n := by
        unfold vLen; have : (j + 1) * wS n ≤ nS n * wS n := Nat.mul_le_mul_right _ hj; nlinarith
      omega
    have ht : (slotAt n z j).tail.length = 2 * n := by simp [hs, wS]
    refine ⟨by simp only [List.length_take, ht]; omega, ?_⟩
    refine (valBE_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [List.length_drop, ht]; omega

section W
variable (I : RSVLInstance) (hW : I.WF)
include hW

theorem n_eq : I.v0.length = I.m := hW.2.2.2.2.2.2.2

theorem S_len (x : List Bool) : (I.S.eval x).length = I.v0.length := by
  rw [n_eq I hW]; unfold Circuit.eval; simp [hW.2.2.1]

theorem log_le : 2 * Nat.log 2 I.L + 3 ≤ nS I.v0.length := by
  unfold nS; rw [n_eq I hW]
  have hL := hW.2.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos I.L with h | h
  · simp [h]
  · have := Nat.log_lt_of_lt_pow (by omega) hL; omega

theorem T_lt (hp : I.Promise) : (DI I).T < 2 ^ wC I.v0.length := by
  have hT := (C1 I.S.eval (accB I) I.v0 I.L
    (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))).2.2
  have hL := hW.2.2.2.2.2.2.1
  rw [← n_eq I hW] at hL
  unfold wC
  have h1 : I.L ^ 2 < (2 ^ I.v0.length) ^ 2 := Nat.pow_lt_pow_left hL (by norm_num)
  have h2 : 2 ^ (2 * I.v0.length + 2) = 4 * (2 ^ I.v0.length) ^ 2 := by ring
  simp only [DI] at *
  omega

theorem trans_rep (hp : I.Promise) (y : V) (hy : Rep I.v0.length y) (k' : ℕ) (hk : k' ≤ (DI I).T) (A : Finset ℕ) :
    Rep I.v0.length (k', Pebble.trans I.S.eval I.v0 A ((DI I).I k') y.2) := by
  have hG := bennett_good I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))
  refine ⟨(lt_of_le_of_lt hk (T_lt I hW hp)), ?_, ?_⟩
  · simp only [Pebble.trans, List.length_map, Finset.length_sort]
    exact (bennett_card _ _ _ _ k').trans (log_le I hW)
  · intro p hp'
    simp only [Pebble.trans, List.mem_map, Finset.mem_sort] at hp'
    obtain ⟨i, hi, rfl⟩ := hp'
    have hiL : i ≤ I.L := hG.bound k' hk i hi
    have hL := hW.2.2.2.2.2.2.1
    rw [← n_eq I hW] at hL
    refine ⟨?_, by omega⟩
    split_ifs
    · unfold lookup
      cases h : y.2.find? (fun p => p.2 = i) with
      | none => simp
      | some q => simpa using (hy.2.2 q (List.mem_of_find?_eq_some h)).1
    · exact S_len I hW _

theorem succ_rep (hp : I.Promise) (y : V) (hy : Rep I.v0.length y) : Rep I.v0.length ((DI I).succ y) := by
  unfold Data.succ
  split_ifs with h
  · exact trans_rep I hW hp y hy _ (by omega) _
  · exact hy

theorem pred_rep (hp : I.Promise) (y : V) (hy : Rep I.v0.length y) : Rep I.v0.length ((DI I).pred y) := by
  unfold Data.pred
  split_ifs with h
  · exact trans_rep I hW hp y hy _ (by have := h.1.1; omega) _
  · exact hy

theorem y0_rep (hp : I.Promise) : Rep I.v0.length (DI I).y0 := by
  have hG := bennett_good I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))
  have h0 : (DI I).I 0 = {0} := hG.init
  refine ⟨by simp [Data.y0, Data.honest], ?_, ?_⟩
  · simp [Data.y0, Data.honest, h0, nS]
  · intro p hp'
    simp only [Data.y0, Data.honest, h0, Finset.sort_singleton, List.map_cons, List.map_nil, List.mem_singleton] at hp'
    subst hp'
    simp [DI, bennett]

/-! ### The parsed maps are the abstract ones -/

theorem sF_eq : sF (iRep I) = I.S.eval := by
  funext x; unfold sF iRep; exact evalR_rep I.S x

theorem vF_eq : vF (iRep I) = accB I := by
  funext v i
  unfold vF iRep accB
  simp only
  rw [evalR_rep, n_eq I hW]
  cases h : acc1 (I.V.eval (v ++ bitsBE I.m i))
  · symm; simp only [decide_eq_false_iff_not]; intro h'; rw [(acc1_iff _).2 h'] at h; simp at h
  · symm; simp only [decide_eq_true_eq]; exact (acc1_iff _).1 h

theorem succP_eq (y : V) : succP (iRep I, y) = (DI I).succ y := by
  unfold succP; rw [sF_eq I hW, vF_eq I hW]; exact succC_eq _ _ _ _ y

theorem predP_eq (y : V) : predP (iRep I, y) = (DI I).pred y := by
  unfold predP; rw [sF_eq I hW, vF_eq I hW]; exact predC_eq _ _ _ _ y

theorem meterP_eq (y : V) : meterP (iRep I, y) = (DI I).meter y := by
  unfold meterP; rw [vF_eq I hW]; exact meterC_eq I.S.eval _ I.v0 _ y

end W
end PPADSIS.SubexpSIS.Concrete
end


/-! ## Part: C3_bits -/
section
/-! # The bit-string maps of the reduction -/

namespace PPADSIS.SubexpSIS.Concrete
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Transfer

def eqB (a b : List Bool) : Bool := decide (a.length = b.length) && ((a.zip b).filter (fun p => p.1 != p.2)).isEmpty

theorem eqB_iff (a b : List Bool) : eqB a b = true ↔ a = b := by
  unfold eqB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff, bne_iff_ne, ne_eq,
    Bool.not_eq_true, not_not]
  constructor
  · rintro ⟨hl, hz⟩
    apply List.ext_getElem hl
    intro i h1 h2
    have := hz (a[i], b[i]) (by rw [List.mem_iff_getElem]; exact ⟨i, by simp [h1, h2], by simp⟩)
    simpa using this
  · rintro rfl
    refine ⟨rfl, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp

def nOf (ir : IR) : ℕ := ir.2.2.2.2.length
def canonB (a : IR × List Bool) : Bool :=
  decide (a.2.length = vLen (nOf a.1)) && eqB (encV (nOf a.1) (decV (nOf a.1) a.2)) a.2
def Sbit (a : IR × List Bool) : List Bool :=
  if canonB a then encV (nOf a.1) (succP (a.1, decV (nOf a.1) a.2)) else a.2
def Pbit (a : IR × List Bool) : List Bool :=
  if canonB a then encV (nOf a.1) (predP (a.1, decV (nOf a.1) a.2)) else a.2
def Mval (a : IR × List Bool) : ℕ := if canonB a then meterP (a.1, decV (nOf a.1) a.2) else 0
def Mbit (a : IR × List Bool) : List Bool := bitsBE (vLen (nOf a.1) + 1) (Mval a)

/-! ### Agreement with the transferred line -/

section A
variable (I : RSVLInstance) (hW : I.WF)
include hW

theorem canonB_iff (z : List Bool) :
    canonB (iRep I, z) = true ↔ Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold canonB Canon nOf iRep
  simp only [Bool.and_eq_true, decide_eq_true_eq, eqB_iff]

theorem Sbit_eq (z : List Bool) :
    Sbit (iRep I, z) = Sb (DI I) (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold Sbit Sb
  by_cases h : Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z
  · rw [if_pos ((canonB_iff I hW z).2 h), if_pos h]
    show encV I.v0.length (succP (iRep I, _)) = _
    rw [succP_eq I hW]; rfl
  · rw [if_neg (fun h' => h ((canonB_iff I hW z).1 h')), if_neg h]

theorem Pbit_eq (z : List Bool) :
    Pbit (iRep I, z) = Pb (DI I) (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold Pbit Pb
  by_cases h : Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z
  · rw [if_pos ((canonB_iff I hW z).2 h), if_pos h]
    show encV I.v0.length (predP (iRep I, _)) = _
    rw [predP_eq I hW]; rfl
  · rw [if_neg (fun h' => h ((canonB_iff I hW z).1 h')), if_neg h]

theorem Mval_eq (z : List Bool) :
    Mval (iRep I, z) = Mb (DI I) (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold Mval Mb
  by_cases h : Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z
  · rw [if_pos ((canonB_iff I hW z).2 h), if_pos h]
    show meterP (iRep I, _) = _
    rw [meterP_eq I hW]; rfl
  · rw [if_neg (fun h' => h ((canonB_iff I hW z).1 h')), if_neg h]

end A

/-! ### Polynomial time -/

section P
variable {α : Type} [Coding α] [Inhabited α]

theorem bitsBEL_c {β : Type} [Coding β] [Inhabited β] {w : α → List β} {a : α → ℕ} (hw : Poly w) (ha : Poly a) :
    Poly (fun x => bitsBE (w x).length (a x)) := by
  have e : (fun x => bitsBE (w x).length (a x)) =
      fun x => (List.range (w x).length).reverse.map (fun t => (Nat.bits (a x))[t]?.getD false) := by
    funext x; rw [bitsBE_eq]
  rw [e]
  refine Poly.list_map (f := fun x (t : ℕ) => (Nat.bits (a x))[t]?.getD false) ?_
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (range_c hw))
  exact Poly.list_getD_comp false (Poly.comp bits_poly (Poly.comp ha Poly.fst)) Poly.snd

/-- A unary list of length `vLen |u| + 1`. -/
def uV (u : List Bool) : List Unit :=
  (List.range (nS u.length)).flatMap (fun _ => List.replicate (wS u.length) ()) ++ List.replicate (wC u.length + 1) ()

theorem uV_len (u : List Bool) : (uV u).length = vLen u.length + 1 := by
  simp [uV, vLen, List.length_flatMap, List.sum_replicate]; ring

theorem repU_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.replicate (c1 * (u x).length + c0) ()) := by
  have e : (fun x => List.replicate (c1 * (u x).length + c0) ()) = fun x => uLin c1 c0 (u x) := by
    funext x; rw [unit_list_eq (uLin c1 c0 (u x)), uLin_len]
  rw [e]; exact uLin_c c1 c0 hu

theorem uV_c {u : α → List Bool} (hu : Poly u) : Poly (fun x => uV (u x)) := by
  unfold uV nS wS wC
  refine app_c (Poly.list_flatMap (f := fun x (_ : ℕ) => List.replicate (2 * (u x).length + 1) ()) ?_ ?_) ?_
  · exact repU_c 2 1 (Poly.comp hu Poly.fst)
  · exact rangeLin_c 2 3 hu
  · have := repU_c 2 3 hu; simpa [Nat.add_assoc] using this

end P

theorem nOfV_c {α : Type} [Coding α] [Inhabited α] {a : α → IR × List Bool} (ha : Poly a) :
    Poly (fun x => (a x).1.2.2.2.2) := by fun_prop

attribute [local irreducible] encV decV succP predP meterP

theorem vLen_c {α : Type} [Coding α] {n : α → ℕ} (hn : Poly n) : Poly (fun x => vLen (n x)) := by
  unfold vLen wC nS wS
  exact add_c (add_c (mul_c (const_c 2) hn) (const_c 2))
    (mul_c (add_c (mul_c (const_c 2) hn) (const_c 3)) (add_c (mul_c (const_c 2) hn) (const_c 1)))

theorem eqB_c {α : Type} [Coding α] [Inhabited α] {u v : α → List Bool} (hu : Poly u) (hv : Poly v) :
    Poly (fun a => eqB (u a) (v a)) := by
  have e : (fun a => eqB (u a) (v a)) = fun a => (decide ((u a).length = (v a).length) &&
      (((u a).zip (v a)).filter (fun p => p.1 != p.2)).isEmpty) := rfl
  rw [e]
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c hu) (len_c hv)) ?_)
  have hb : Poly (fun x : α × (Bool × Bool) => x.2.1 != x.2.2) := by
    have e : (fun x : α × (Bool × Bool) => x.2.1 != x.2.2) =
        fun x => (x.2.1 && !x.2.2) || (!x.2.1 && x.2.2) := by
      funext x; cases x.2.1 <;> cases x.2.2 <;> rfl
    rw [e]; fun_prop
  exact Poly.comp Poly.list_empty (Poly.list_filter (f := fun (_ : α) (p : Bool × Bool) => p.1 != p.2)
    hb (Poly.comp Poly.list_zip (Poly.pair hu hv)))

theorem canonB_poly : Poly canonB := by
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have e : canonB = fun a => (decide (a.2.length = vLen a.1.2.2.2.2.length) &&
      eqB (encV a.1.2.2.2.2.length (decV a.1.2.2.2.2.length a.2)) a.2) := rfl
  rw [e]
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c Poly.snd) (vLen_c (len_c hv)))
    (eqB_c (encV_c hv (decV_c hv Poly.snd)) Poly.snd))

attribute [local irreducible] canonB

theorem Sbit_poly : Poly Sbit := by
  unfold Sbit nOf
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have hs : Poly (fun a : IR × List Bool => succP (a.1, decV a.1.2.2.2.2.length a.2)) :=
    Poly.comp succP_poly (Poly.pair Poly.fst (decV_c hv Poly.snd))
  exact Poly.ite canonB_poly (encV_c hv hs) Poly.snd

theorem Pbit_poly : Poly Pbit := by
  unfold Pbit nOf
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have hs : Poly (fun a : IR × List Bool => predP (a.1, decV a.1.2.2.2.2.length a.2)) :=
    Poly.comp predP_poly (Poly.pair Poly.fst (decV_c hv Poly.snd))
  exact Poly.ite canonB_poly (encV_c hv hs) Poly.snd

theorem Mbit_poly : Poly Mbit := by
  unfold Mbit Mval nOf
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have hm : Poly (fun a : IR × List Bool => if canonB a then meterP (a.1, decV a.1.2.2.2.2.length a.2) else 0) :=
    Poly.ite canonB_poly (Poly.comp meterP_poly (Poly.pair Poly.fst (decV_c hv Poly.snd))) (const_c 0)
  have := bitsBEL_c (uV_c hv) hm
  simpa only [uV_len] using this

end PPADSIS.SubexpSIS.Concrete
end


/-! ## Part: C3_R1 -/
section
/-! # The instance map `R1` -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

/-! ### Bridges (as in the proof of `searchRTC_polyTime_sized`) -/

noncomputable def wordProgram {f : List Bool → List Bool} (h : Poly f) : PolyProgram id id f :=
  ((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).congr _ (fun _ => rfl)

theorem ptc_of_poly {M : List Bool → List Bool} (h : Poly M) : QAlgorithms.Complexity.PolyTimeComputable M :=
  ⟨(wordProgram h).stock⟩

/-! ### Hard-wiring a suffix of the input -/

/-- Fix the last `|T|` inputs of `C` to `T` by constant gates (wire numbers are unchanged). -/
def hw (N : ℕ) (T : List Bool) (C : Circuit) : Circuit := ⟨N, T.map Gate.const ++ C.gates, C.outs⟩

theorem const_fold (T z : List Bool) : T.foldl (fun x y => x ++ [y]) z = z ++ T := by
  induction T generalizing z with
  | nil => simp
  | cons b T ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem hw_eval (N : ℕ) (T : List Bool) (C : Circuit) (z : List Bool) : (hw N T C).eval z = C.eval (z ++ T) := by
  unfold hw Circuit.eval
  simp only [List.foldl_append, List.foldl_map, Gate.value, const_fold]

theorem hw_WF (N : ℕ) (T : List Bool) (C : Circuit) (hC : C.WF) (hn : C.nIn = N + T.length) : (hw N T C).WF := by
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨fun k hk => ?_, fun o ho => ?_, h3⟩
  · simp only [hw, List.length_append, List.length_map] at hk ⊢
    rcases Nat.lt_or_ge k T.length with h | h
    · rw [List.getElem_append_left (by simpa using h)]; simp [Gate.WF]
    · rw [List.getElem_append_right (by simpa using h)]
      have := h1 (k - T.length) (by simp at h ⊢; omega)
      simp only [List.length_map] at this ⊢
      rw [hn, show N + T.length + (k - T.length) = N + k by omega] at this
      exact this
  · have := h2 o ho; simp [hw]; omega

theorem hw_enc (N : ℕ) (T : List Bool) (C : Circuit) :
    (hw N T C).enc = encNat N ++ encNat (T.length + natVal (C.enc.drop (pLen C.enc))) ++
      T.flatMap (fun b => [false, false, b]) ++ C.enc.drop (pLen C.enc + pLen (C.enc.drop (pLen C.enc))) := by
  have e1 : C.enc = encNat C.nIn ++ (encNat C.gates.length ++ (C.gates.flatMap Gate.enc ++
      encNat C.outs.length ++ C.outs.flatMap encNat)) := by simp [Circuit.enc]
  have p1 : pLen C.enc = (encNat C.nIn).length := by rw [e1, pLen_enc]
  have d1 : C.enc.drop (pLen C.enc) = encNat C.gates.length ++ (C.gates.flatMap Gate.enc ++
      encNat C.outs.length ++ C.outs.flatMap encNat) := by rw [p1]; conv_lhs => rw [e1]; rw [List.drop_left]
  have p2 : pLen (C.enc.drop (pLen C.enc)) = (encNat C.gates.length).length := by rw [d1, pLen_enc]
  rw [p2, d1, natVal_enc', p1]
  conv_rhs => rw [e1, ← List.drop_drop, List.drop_left, List.drop_left]
  simp [hw, Circuit.enc, Gate.enc, List.flatMap_append, List.flatMap_map]

/-! ### The word maps -/

/-- Split `z ++ reverse (encStr d)` into `(d, z)`. -/
def splitW (w : List Bool) : List Bool × List Bool := (pBits w.reverse, (w.reverse.drop (pLen w.reverse)).reverse)

theorem splitW_eq (d z : List Bool) : splitW (z ++ (encStr d).reverse) = (d, z) := by
  unfold splitW
  rw [List.reverse_append, List.reverse_reverse, pBits_enc, drop_enc, List.reverse_reverse]

def fS (w : List Bool) : List Bool := Sbit (parseI (splitW w).1, (splitW w).2)
def fP (w : List Bool) : List Bool := Pbit (parseI (splitW w).1, (splitW w).2)
def fM (w : List Bool) : List Bool := Mbit (parseI (splitW w).1, (splitW w).2)

theorem splitW_poly : Poly splitW := by
  unfold splitW
  have hr : Poly (fun w : List Bool => w.reverse) := QMCNumericRuntime.parser_reverse_poly
  exact Poly.pair (pBits_c hr) (Poly.comp QMCNumericRuntime.parser_reverse_poly (drop_c hr (pLen_c hr)))

theorem arg_poly : Poly (fun w : List Bool => (parseI (splitW w).1, (splitW w).2)) :=
  Poly.pair (Poly.comp parseI_poly (Poly.comp Poly.fst splitW_poly)) (Poly.comp Poly.snd splitW_poly)

theorem fS_poly : Poly fS := Poly.comp (f := Sbit) (g := fun w => (parseI (splitW w).1, (splitW w).2)) Sbit_poly arg_poly
theorem fP_poly : Poly fP := Poly.comp (f := Pbit) (g := fun w => (parseI (splitW w).1, (splitW w).2)) Pbit_poly arg_poly
theorem fM_poly : Poly fM := Poly.comp (f := Mbit) (g := fun w => (parseI (splitW w).1, (splitW w).2)) Mbit_poly arg_poly

/-! ### The circuit families -/

noncomputable def CS : ℕ → ℕ → Circuit := Classical.choose (uniform_circuits (wordProgram fS_poly))
noncomputable def CP : ℕ → ℕ → Circuit := Classical.choose (uniform_circuits (wordProgram fP_poly))
noncomputable def CM : ℕ → ℕ → Circuit := Classical.choose (uniform_circuits (wordProgram fM_poly))


/-! ### The reduction -/

def tail (I : RSVLInstance) : List Bool := (encStr I.enc).reverse
def nI (I : RSVLInstance) : ℕ := I.v0.length
def NI (I : RSVLInstance) : ℕ := vLen (nI I)

/-- **The instance map.** -/
noncomputable def R1 (I : RSVLInstance) : EOMLInstance where
  m := NI I
  S := hw (NI I) (tail I) (CS (NI I + (tail I).length) (NI I))
  P := hw (NI I) (tail I) (CP (NI I + (tail I).length) (NI I))
  M := hw (NI I) (tail I) (CM (NI I + (tail I).length) (NI I + 1))
  v0 := encV (nI I) (0, [(I.v0, 0)])

end PPADSIS.SubexpSIS.Reduction
end


/-! ## Part: C3_R1ok -/
section
/-! # Correctness of `R1` -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

theorem fam_spec {f : List Bool → List Bool} (hf : Poly f) :
    let C := Classical.choose (uniform_circuits (wordProgram hf))
    Poly (fun u : List Unit × List Unit => (C u.1.length u.2.length).enc) ∧
    ∀ n m : ℕ, (C n m).WF ∧ (C n m).nIn = n ∧ (C n m).outs.length = m ∧
      ∀ x : List Bool, x.length = n → (f x).length = m → (C n m).eval x = f x := by
  intro C
  obtain ⟨h1, c, h2⟩ := Classical.choose_spec (uniform_circuits (wordProgram hf))
  exact ⟨h1, fun n m => ⟨(h2 n m).1, (h2 n m).2.1, (h2 n m).2.2.1, (h2 n m).2.2.2.2⟩⟩

section I
variable (I : RSVLInstance) (hp : I.Promise)
include hp

local notation "n" => I.v0.length
local notation "N" => vLen I.v0.length
local notation "e" => encV I.v0.length
local notation "d" => decV I.v0.length

theorem hW : I.WF := hp.1

theorem Sb_len (z : List Bool) (hz : z.length = N) : (Sb (DI I) e d N z).length = N := by
  unfold Sb
  split_ifs
  · exact encV_len _ _ (succ_rep I hp.1 hp _ (decV_rep _ z hz))
  · exact hz

theorem Pb_len (z : List Bool) (hz : z.length = N) : (Pb (DI I) e d N z).length = N := by
  unfold Pb
  split_ifs
  · exact encV_len _ _ (pred_rep I hp.1 hp _ (decV_rep _ z hz))
  · exact hz

theorem split_I (z : List Bool) : (parseI (splitW (z ++ tail I)).1, (splitW (z ++ tail I)).2) = (iRep I, z) := by
  unfold tail; rw [splitW_eq, parseI_enc]

theorem S_eval (z : List Bool) (hz : z.length = N) : (R1 I).S.eval z = Sb (DI I) e d N z := by
  have := (fam_spec fS_poly).2 (NI I + (tail I).length) (NI I)
  show (hw (NI I) (tail I) (CS _ _)).eval z = _
  rw [hw_eval]
  have hf : fS (z ++ tail I) = Sb (DI I) e d N z := by
    unfold fS; rw [split_I I hp, Sbit_eq I hp.1]
  rw [← hf]
  exact this.2.2.2 _ (by simp [hz, NI, nI]) (by rw [hf]; exact Sb_len I hp z hz)

theorem P_eval (z : List Bool) (hz : z.length = N) : (R1 I).P.eval z = Pb (DI I) e d N z := by
  have := (fam_spec fP_poly).2 (NI I + (tail I).length) (NI I)
  show (hw (NI I) (tail I) (CP _ _)).eval z = _
  rw [hw_eval]
  have hf : fP (z ++ tail I) = Pb (DI I) e d N z := by
    unfold fP; rw [split_I I hp, Pbit_eq I hp.1]
  rw [← hf]
  exact this.2.2.2 _ (by simp [hz, NI, nI]) (by rw [hf]; exact Pb_len I hp z hz)

theorem Mb_le (z : List Bool) : Mb (DI I) e d N z ≤ 2 ^ N := by
  unfold Mb Data.meter
  have hT := T_lt I hp.1 hp
  have hw : 2 ^ wC n ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by unfold vLen; omega)
  split_ifs with h1 h2
  · have := h2.1; omega
  · omega
  · omega

theorem meter_eval (z : List Bool) (hz : z.length = N) : (R1 I).meter z = Mb (DI I) e d N z := by
  have := (fam_spec fM_poly).2 (NI I + (tail I).length) (NI I + 1)
  have hf : fM (z ++ tail I) = bitsBE (N + 1) (Mb (DI I) e d N z) := by
    unfold fM; rw [split_I I hp]; unfold Mbit; rw [Mval_eq I hp.1]; rfl
  have hev : (R1 I).M.eval z = bitsBE (N + 1) (Mb (DI I) e d N z) := by
    show (hw (NI I) (tail I) (CM _ _)).eval z = _
    rw [hw_eval, ← hf]
    exact this.2.2.2 _ (by simp [hz, NI, nI]) (by rw [hf, bitsBE_len]; rfl)
  unfold EOMLInstance.meter
  rw [hev, valBE_bitsBE]
  have h := Mb_le I hp z
  have : Mb (DI I) e d N z < 2 ^ (N + 1) := by have h2 : 1 ≤ 2 ^ (vLen I.v0.length) := Nat.one_le_two_pow; rw [pow_succ]; omega
  rw [Nat.mod_eq_of_lt this]
  exact min_eq_left h

theorem y0_eq : (DI I).y0 = (0, [(I.v0, 0)]) := by
  have hG := bennett_good I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))
  have h0 : (DI I).I 0 = {0} := hG.init
  simp [Data.y0, Data.honest, h0]
  rfl

theorem v0_eq : (R1 I).v0 = e (DI I).y0 := by rw [y0_eq I hp]; rfl

theorem R1_WF : (R1 I).WF := by
  have hS := (fam_spec fS_poly).2 (NI I + (tail I).length) (NI I)
  have hP := (fam_spec fP_poly).2 (NI I + (tail I).length) (NI I)
  have hM := (fam_spec fM_poly).2 (NI I + (tail I).length) (NI I + 1)
  refine ⟨hw_WF _ _ _ hS.1 hS.2.1, rfl, hS.2.2.1, hw_WF _ _ _ hP.1 hP.2.1, rfl, hP.2.2.1,
    hw_WF _ _ _ hM.1 hM.2.1, rfl, hM.2.2.1, ?_⟩
  rw [v0_eq I hp]; exact encV_len _ _ (y0_rep I hp.1 hp)

theorem hyps :
    (∀ y, Parse.Rep n y → d (e y) = y) ∧ (∀ y, Parse.Rep n y → (e y).length = N) ∧
    (∀ z : List Bool, z.length = N → Parse.Rep n (d z)) ∧ (∀ y, Parse.Rep n y → Parse.Rep n ((DI I).succ y)) ∧
    (∀ y, Parse.Rep n y → Parse.Rep n ((DI I).pred y)) :=
  ⟨fun y hy => decV_enc _ y hy, fun y hy => encV_len _ y hy, fun z hz => decV_rep _ z hz,
    fun y hy => succ_rep I hp.1 hp y hy, fun y hy => pred_rep I hp.1 hp y hy⟩

theorem R1_guarantee : (R1 I).Guarantee := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hyps I hp
  have hg := (C1 I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))).1
  have gb := guarantee_b (DI I) e d (Parse.Rep n) N h1 h2 h3 h4 h5 (y0_rep I hp.1 hp) hg
  have hl : (e (DI I).y0).length = N := h2 _ (y0_rep I hp.1 hp)
  refine ⟨R1_WF I hp, ?_, ?_, ?_⟩
  · rw [v0_eq I hp, P_eval I hp _ hl]; exact gb.1
  · rw [v0_eq I hp, S_eval I hp _ hl]; exact gb.2.1
  · rw [v0_eq I hp, meter_eval I hp _ hl]; exact gb.2.2

/-- An EOML solution of `R1 I` decodes to a solution of the abstract line. -/
theorem R1_solution (z : List Bool) (hz : (R1 I).IsSolution z) : (DI I).IsSol (d z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hyps I hp
  obtain ⟨hl, hs⟩ := hz
  have hl' : z.length = N := hl
  have hSl := Sb_len I hp z hl'
  have hPl := Pb_len I hp z hl'
  apply transfer (DI I) e d (Parse.Rep n) N h1 h2 h3 h4 h5 z
  refine ⟨hl', ?_⟩
  rw [← v0_eq I hp]
  rw [S_eval I hp z hl', P_eval I hp z hl', meter_eval I hp z hl', P_eval I hp _ hSl, S_eval I hp _ hPl,
    meter_eval I hp _ hSl, meter_eval I hp _ hPl] at hs
  exact hs

end I
end PPADSIS.SubexpSIS.Reduction
end


/-! ## Part: C3_R1poly -/
section
/-! # `R1` is polynomial-time on descriptions -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

/-- The description of `hw N T C`, computed from that of `C`. -/
def hwE (N : ℕ) (T ce : List Bool) : List Bool :=
  encNat N ++ encNat (T.length + natVal (ce.drop (pLen ce))) ++ T.flatMap (fun b => [false, false, b]) ++
    ce.drop (pLen ce + pLen (ce.drop (pLen ce)))

theorem hwE_eq (N : ℕ) (T : List Bool) (C : Circuit) : (hw N T C).enc = hwE N T C.enc := hw_enc N T C

def v0of (w : List Bool) : List Bool := (parseI w).2.2.2.2
def Tof (w : List Bool) : List Bool := (encStr w).reverse
def uN (v : List Bool) : List Unit := (uV v).tail
def uNT (w : List Bool) : List Unit := uN (v0of w) ++ (Tof w).map (fun _ => ())

noncomputable def R1w (w : List Bool) : List Bool :=
  encNat (vLen (v0of w).length) ++
    hwE (vLen (v0of w).length) (Tof w) (CS (uNT w).length (uN (v0of w)).length).enc ++
    hwE (vLen (v0of w).length) (Tof w) (CP (uNT w).length (uN (v0of w)).length).enc ++
    hwE (vLen (v0of w).length) (Tof w) (CM (uNT w).length (uV (v0of w)).length).enc ++
    encStr (encV (v0of w).length (0, [((v0of w), 0)]))

theorem uN_len (v : List Bool) : (uN v).length = vLen v.length := by
  unfold uN; rw [List.length_tail, uV_len]; rfl

theorem R1w_eq (I : RSVLInstance) : R1w I.enc = (R1 I).enc := by
  have hv : v0of I.enc = I.v0 := by unfold v0of; rw [parseI_enc]; rfl
  have hT : Tof I.enc = tail I := rfl
  have h1 : (uNT I.enc).length = NI I + (tail I).length := by
    unfold uNT; rw [hv, hT, List.length_append, uN_len, List.length_map]; rfl
  have h2 : (uN (v0of I.enc)).length = NI I := by rw [hv, uN_len]; rfl
  have h3 : (uV (v0of I.enc)).length = NI I + 1 := by rw [hv, uV_len]; rfl
  unfold R1w
  rw [h1, h2, h3, hT, hv]
  simp only [EOMLInstance.enc, R1, hwE_eq, NI, nI]

/-! ### Polynomial time -/

section S
variable {α : Type} [Coding α] [Inhabited α]

theorem encStr_c {x : α → List Bool} (hx : Poly x) : Poly (fun a => encStr (x a)) := by
  unfold encStr
  refine app_c (Poly.list_flatMap (f := fun (_ : α) (b : Bool) => [true, b]) ?_ hx) (const_c _)
  exact cons_c (const_c true) (cons_c Poly.snd (const_c []))

theorem hwE_c {N : α → ℕ} {T ce : α → List Bool} (hN : Poly N) (hT : Poly T) (hce : Poly ce) :
    Poly (fun a => hwE (N a) (T a) (ce a)) := by
  unfold hwE
  have d1 : Poly (fun a => (ce a).drop (pLen (ce a))) := drop_c hce (pLen_c hce)
  refine app_c (app_c (app_c (encNat_c hN) (encNat_c (add_c (len_c hT) (natVal_c d1)))) ?_)
    (drop_c hce (add_c (pLen_c hce) (pLen_c d1)))
  exact Poly.list_flatMap (f := fun (_ : α) (b : Bool) => [false, false, b])
    (cons_c (const_c false) (cons_c (const_c false) (cons_c Poly.snd (const_c [])))) hT

end S

theorem v0of_poly : Poly v0of := by
  unfold v0of
  exact Poly.comp (f := fun x : IR => x.2.2.2.2) (by fun_prop) parseI_poly
theorem Tof_poly : Poly Tof := by
  unfold Tof; exact Poly.comp QMCNumericRuntime.parser_reverse_poly (encStr_c Poly.identity)
theorem uN_poly : Poly (fun w => uN (v0of w)) := by unfold uN; exact tail_c (uV_c v0of_poly)
theorem uNT_poly : Poly uNT := by
  unfold uNT
  exact app_c uN_poly (Poly.list_map (f := fun (_ : List Bool) (_ : Bool) => ()) (const_c ()) Tof_poly)

attribute [local irreducible] v0of Tof uN uNT hwE

theorem fam_c {f : List Bool → List Bool} (hf : Poly f) {u1 u2 : List Bool → List Unit} (h1 : Poly u1) (h2 : Poly u2) :
    Poly (fun w => (Classical.choose (uniform_circuits (wordProgram hf)) (u1 w).length (u2 w).length).enc) :=
  Poly.comp (f := fun u : List Unit × List Unit =>
      (Classical.choose (uniform_circuits (wordProgram hf)) u.1.length u.2.length).enc)
    (g := fun w => (u1 w, u2 w)) (fam_spec hf).1 (Poly.pair h1 h2)

set_option maxHeartbeats 1000000 in
theorem R1w_poly : Poly R1w := by
  unfold R1w
  have hn : Poly (fun w => (v0of w).length) := len_c v0of_poly
  have hN : Poly (fun w => vLen (v0of w).length) := vLen_c hn
  have hS := hwE_c hN Tof_poly (fam_c fS_poly uNT_poly uN_poly)
  have hP := hwE_c hN Tof_poly (fam_c fP_poly uNT_poly uN_poly)
  have hM := hwE_c hN Tof_poly (fam_c fM_poly uNT_poly (uV_c v0of_poly))
  have hv : Poly (fun w => encStr (encV (v0of w).length (0, [((v0of w), 0)]))) :=
    encStr_c (encV_c v0of_poly (Poly.pair (const_c 0) (cons_c (Poly.pair v0of_poly (const_c 0)) (const_c []))))
  exact app_c (app_c (app_c (app_c (encNat_c hN) hS) hP) hM) hv

theorem R1_polyTime : PPSLattice.PolyTimeOn RSVLInstance.enc (fun I => (R1 I).enc) :=
  ⟨R1w, ptc_of_poly R1w_poly, R1w_eq⟩

end PPADSIS.SubexpSIS.Reduction
end


/-! ## Part: C3_R2 -/
section
/-! # The decoder `R2` -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

/-! ### Counting coin prefixes -/

theorem prefix_count : ∀ (k t : ℕ) (s : List Bool), s.length = t → t ≤ k →
    (∑ c : Fin k → Bool, if (List.ofFn c).take t = s then (1 : ℝ) else 0) = 2 ^ (k - t)
  | 0, t, s, hs, ht => by
    have : t = 0 := by omega
    subst this; have : s = [] := List.eq_nil_of_length_eq_zero hs
    subst this; simp
  | k + 1, 0, s, hs, _ => by
    have : s = [] := List.eq_nil_of_length_eq_zero hs
    subst this; simp [Fintype.card_fun]
  | k + 1, t + 1, s, hs, ht => by
    obtain ⟨b0, s', rfl⟩ : ∃ b0 s', s = b0 :: s' := by
      cases s with
      | nil => simp at hs
      | cons b s' => exact ⟨b, s', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hs
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.take_succ_cons,
      List.cons.injEq]
    rw [Fintype.sum_bool]
    have ih := prefix_count k t s' hs (by omega)
    cases b0 <;> simp [ih] <;> ring_nf

open Classical in
theorem coin_prefix (k : ℕ) (s : List Bool) (hk : s.length ≤ k) (E : List Bool → Prop)
    (hE : ∀ c : List Bool, c.take s.length = s → E c) :
    coinAvg k (fun c => if E (List.ofFn c) then 1 else 0) ≥ 1 / 2 ^ s.length := by
  unfold coinAvg
  have hc := prefix_count k s.length s rfl hk
  have hle : (∑ c : Fin k → Bool, if (List.ofFn c).take s.length = s then (1 : ℝ) else 0) ≤
      ∑ c : Fin k → Bool, if E (List.ofFn c) then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum; intro c _
    by_cases h : (List.ofFn c).take s.length = s
    · rw [if_pos h, if_pos (hE _ h)]
    · rw [if_neg h]; split_ifs <;> norm_num
  rw [hc] at hle
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 : ℝ) ^ k = 2 ^ (k - s.length) * 2 ^ s.length := by rw [← pow_add]; congr 1; omega
  rw [this, one_mul]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-! ### The decoder -/

/-- Pebble number `valBE (first t coins)` of the decoded vertex. -/
def pick (ir : IR) (z c : List Bool) : List Bool × ℕ :=
  (decV ir.2.2.2.2.length z).2.getD (valBE (c.take (Nat.size (nS ir.2.2.2.2.length)))) ([], 0)

/-- A pebble written as an RSVL solution: a sink if its index is `L`, a false positive otherwise. -/
def emit (ir : IR) (p : List Bool × ℕ) : List Bool :=
  if p.2 = ir.2.2.2.1 then false :: p.1 else true :: (p.1 ++ bitsBE ir.2.2.2.2.length p.2)

def out2 (ir : IR) (z c : List Bool) : List Bool := emit ir (pick ir z c)

noncomputable def R2 : CoinAlg decoderCode where
  coins := Polynomial.X
  run := fun a c => out2 (iRep a.1) a.2 c

/-! ### `R2` is PPT -/

def R2w (w : List Bool) : List Bool :=
  out2 (parseI (pBits (pBits w))) ((pBits w).drop (pLen (pBits w))) (w.drop (pLen w))

theorem R2w_eq (a : RSVLInstance × List Bool) (c : List Bool) : R2w (encStr (decoderCode a) ++ c) = R2.run a c := by
  unfold R2w
  rw [pBits_enc, drop_enc]
  show out2 _ _ c = out2 (iRep a.1) a.2 c
  unfold decoderCode encPair
  rw [pBits_enc, drop_enc, parseI_enc]

theorem pick_poly : Poly (fun x : IR × List Bool × List Bool => pick x.1 x.2.1 x.2.2) := by
  unfold pick
  have hv : Poly (fun x : IR × List Bool × List Bool => x.1.2.2.2.2) := by fun_prop
  have hy := decV_c hv (Poly.comp Poly.fst Poly.snd)
  have hj : Poly (fun x : IR × List Bool × List Bool => valBE (x.2.2.take (Nat.size (nS x.1.2.2.2.2.length)))) := by
    refine valBE_c (take_c (by fun_prop) (Poly.comp size_poly ?_))
    unfold nS; exact add_c (mul_c (const_c 2) (len_c hv)) (const_c 3)
  have e : (fun x : IR × List Bool × List Bool =>
      (decV x.1.2.2.2.2.length x.2.1).2.getD (valBE (x.2.2.take (Nat.size (nS x.1.2.2.2.2.length)))) ([], 0)) =
      fun x => (decV x.1.2.2.2.2.length x.2.1).2[valBE (x.2.2.take (Nat.size (nS x.1.2.2.2.2.length)))]?.getD ([], 0) := by
    funext x; rw [List.getD_eq_getElem?_getD]
  rw [e]; exact Poly.list_getD_comp _ (Poly.comp Poly.snd hy) hj

theorem emit_poly : Poly (fun x : IR × (List Bool × ℕ) => emit x.1 x.2) := by
  unfold emit
  have hv : Poly (fun x : IR × (List Bool × ℕ) => x.1.2.2.2.2) := by fun_prop
  exact Poly.ite_prop (p := fun x : IR × (List Bool × ℕ) => x.2.2 = x.1.2.2.2.1)
    (Poly.nat_eq_comp (by fun_prop) (by fun_prop)) (cons_c (const_c false) (by fun_prop))
    (cons_c (const_c true) (app_c (by fun_prop) (bitsBE1_c hv (by fun_prop))))

attribute [local irreducible] pick emit

theorem out2_poly : Poly (fun x : IR × List Bool × List Bool => out2 x.1 x.2.1 x.2.2) := by
  unfold out2
  exact Poly.comp (f := fun x : IR × (List Bool × ℕ) => emit x.1 x.2) (g := fun x : IR × List Bool × List Bool => (x.1, pick x.1 x.2.1 x.2.2))
    emit_poly (Poly.pair Poly.fst pick_poly)

attribute [local irreducible] out2

set_option maxHeartbeats 1000000 in
theorem R2w_poly : Poly R2w := by
  unfold R2w
  have h1 : Poly (fun w : List Bool => pBits w) := pBits_c Poly.identity
  have h2 : Poly (fun w : List Bool => parseI (pBits (pBits w))) := Poly.comp parseI_poly (pBits_c h1)
  have h3 : Poly (fun w : List Bool => (pBits w).drop (pLen (pBits w))) := drop_c h1 (pLen_c h1)
  have h4 : Poly (fun w : List Bool => w.drop (pLen w)) := drop_c Poly.identity (pLen_c Poly.identity)
  exact Poly.comp (f := fun x : IR × List Bool × List Bool => out2 x.1 x.2.1 x.2.2) out2_poly
    (Poly.pair h2 (Poly.pair h3 h4))

theorem R2_PPT : R2.IsPPT := ⟨R2w, ptc_of_poly R2w_poly, fun a c _ => R2w_eq a c⟩

end PPADSIS.SubexpSIS.Reduction
end


/-! ## Part: C3_final -/
section
/-! # Theorem 3.3 -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

theorem enc_len_ge (I : RSVLInstance) : 2 * I.v0.length + 1 ≤ I.enc.length := by
  unfold RSVLInstance.enc encStr; simp; omega

/-- A good pebble of the decoded vertex, written by `emit`, is an RSVL solution. -/
theorem emit_sol (I : RSVLInstance) (hp : I.Promise) (p : List Bool × ℕ) (hl : p.1.length = I.v0.length)
    (hV : accB I p.1 p.2 = true) (hL : p.2 ≤ I.L) (hb : p.2 = I.L ∨ p.1 ≠ I.S.eval^[p.2] I.v0) :
    I.IsSolution (emit (iRep I) p) := by
  have hW := hp.1
  have hn := n_eq I hW
  have hacc := (accB_iff I _ _).1 hV
  by_cases h : p.2 = I.L
  · have e : emit (iRep I) p = false :: p.1 := by unfold emit; rw [if_pos (show p.2 = (iRep I).2.2.2.1 from h)]
    rw [e]
    left; exact ⟨p.1, rfl, by rw [hl, hn], by rw [← h]; exact hacc⟩
  · have e : emit (iRep I) p = true :: (p.1 ++ bitsBE I.v0.length p.2) := by unfold emit; rw [if_neg (show ¬ p.2 = (iRep I).2.2.2.1 from h)]; rfl
    rw [e]
    right
    have hne : p.1 ≠ I.iter p.2 := by
      rcases hb with hb | hb
      · exact absurd hb h
      · exact hb
    refine ⟨p.1, p.2, by rw [hn], by rw [hl, hn], ?_, hacc, hne⟩
    have := hW.2.2.2.2.2.2.1; omega

theorem R2_success (I : RSVLInstance) (hp : I.Promise) (z : List Bool) (hz : (R1 I).IsSolution z) :
    R2.prob (I, z) I.IsSolution ≥ 1 / ((I.enc.length : ℝ) + 2) ^ 2 := by
  have hW := hp.1
  set n := I.v0.length
  have hzl : z.length = vLen n := hz.1
  set y := decV n z
  have hsol := R1_solution I hp z hz
  have hC1 := (C1 I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))).2.1 y hsol
  obtain ⟨-, -, p, hpm, hV, hL, hb⟩ := hC1
  have hrep := decV_rep n z hzl
  obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.1 hpm
  have hj0' : j0 < nS n := lt_of_lt_of_le hj0 hrep.2.1
  set t := Nat.size (nS n)
  have hjt : j0 < 2 ^ t := lt_trans hj0' (Nat.lt_size_self _)
  set s := bitsBE t j0
  have hs : s.length = t := bitsBE_len _ _
  -- the event
  have hE : ∀ c : List Bool, c.take s.length = s → I.IsSolution (R2.run (I, z) c) := by
    intro c hc
    show I.IsSolution (out2 (iRep I) z c)
    have hpick : pick (iRep I) z c = y.2[j0] := by
      unfold pick
      simp only [iRep]
      rw [hs] at hc
      rw [hc, valBE_bitsBE, Nat.mod_eq_of_lt hjt, List.getD_eq_getElem _ _ hj0]
    unfold out2; rw [hpick]
    exact emit_sol I hp _ (hrep.2.2 _ hpm).1 hV hL hb
  -- enough coins
  have hk : s.length ≤ R2.numCoins (I, z) := by
    rw [hs]
    show t ≤ Polynomial.eval (decoderCode (I, z)).length Polynomial.X
    rw [Polynomial.eval_X]
    unfold decoderCode encPair encStr
    simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
    have h1 : t ≤ nS n := Nat.size_le.2 Nat.lt_two_pow_self
    have h2 := enc_len_ge I
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    unfold nS at h1; omega
  have hpr := coin_prefix (R2.numCoins (I, z)) s hk (fun c => I.IsSolution (R2.run (I, z) c)) hE
  refine le_trans ?_ hpr
  rw [hs]
  -- 2^t ≤ 2 (2n+3) ≤ (|I| + 2)^2
  have h1 : 2 ^ t ≤ 2 * nS n := by
    have hpos : nS n ≠ 0 := by unfold nS; omega
    have : 2 ^ (t - 1) ≤ nS n := Pebble.pow_size_sub_le (nS n) hpos
    have ht1 : 1 ≤ t := by
      have : 0 < Nat.size (nS n) := Nat.size_pos.2 (by unfold nS; omega)
      omega
    calc 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * nS n := by omega
  have h2 : 2 * nS n ≤ (I.enc.length + 2) ^ 2 := by
    have := enc_len_ge I; unfold nS; nlinarith
  have h3 : (2 : ℝ) ^ t ≤ ((I.enc.length : ℝ) + 2) ^ 2 := by exact_mod_cast h1.trans h2
  exact one_div_le_one_div_of_le (by positivity) h3

end PPADSIS.SubexpSIS.Reduction

namespace PPADSIS.SubexpSIS.Reduction

/-- **Theorem 3.3.** RSVL reduces to EOML by a randomized Karp reduction with a deterministic
instance map and success probability `|I|^{−O(1)}`. -/
theorem theorem_3_3_proof :
    ∃ (R1 : RSVLInstance → EOMLInstance) (R2 : CoinAlg decoderCode),
      IsRandKarpRSVLtoEOML R1 R2 :=
  ⟨Reduction.R1, Reduction.R2, Reduction.R1_polyTime, Reduction.R2_PPT, 2, fun I hp =>
    ⟨Reduction.R1_guarantee I hp, fun z hz => Reduction.R2_success I hp z hz⟩⟩

end PPADSIS.SubexpSIS.Reduction

end

theorem solution :
    ∃ (R1 : PPADSIS.SubexpSIS.RSVLInstance → PPADSIS.SubexpSIS.EOMLInstance)
      (R2 : PPADSIS.SubexpSIS.CoinAlg PPADSIS.SubexpSIS.decoderCode),
      PPADSIS.SubexpSIS.IsRandKarpRSVLtoEOML R1 R2 :=
  PPADSIS.SubexpSIS.Reduction.theorem_3_3_proof
