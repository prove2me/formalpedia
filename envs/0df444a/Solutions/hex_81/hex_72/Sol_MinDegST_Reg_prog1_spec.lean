-- Prove2me | solution 1 for MinDegST.Reg.prog1_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:31:54.123153+00:00
-- url     : https://prove2.me/submissions/4dabf4b7-4e5d-4598-8895-053f5a046b31

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Theorems.hex_39.hex_87.Thm_MinDegST_Reg_core_spec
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

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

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
/-! The abstract model of the region procedure on a rooted tree: connected node sets, the merge
step, and the union-find state with union by size. -/

set_option autoImplicit false

namespace MinDegST.Reg

open Function

/-! ## Rooted trees -/

/-! ## The merge step -/

/-! ## The family of classes -/

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
/-! The union-find part of the program: `find`, `cover`, `union`, `merge`. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Memory layout -/

theorem Inst.card_le {n H0 V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    (g : Inst n H0 V T r pr dep) : T.card ≤ n := by
  have : T ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (g.sub v hv)
  simpa using Finset.card_le_card this

/-! ## `find` -/

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end findsec

/-! ## `cover` and `union` -/

section uops
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end uops

/-! ## `merge` -/

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Reg
end

section
/-! The region procedure on one molecule: breadth-first search, initial regions, the queue of
covered nodes, and the output of the regions. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Linked lists -/

theorem LList.mono {σ σ' : Regs} {lo hi hi' : ℕ} (hh : hi ≤ hi')
    (e : ∀ a, lo ≤ a → a < hi → σ' a = σ a) {p : ℤ} {l : List ℕ} (h : LList σ lo hi p l) :
    LList σ' lo hi' p l := by
  induction l generalizing p with
  | nil => exact h
  | cons w t ih =>
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := h
    refine ⟨a, h1, h2, by omega, by rw [e a h2 (by omega)]; exact h4, ?_⟩
    rw [e (a + 1) (by omega) (by omega)]
    exact ih h5

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

end
end MinDegST.Reg
end

section
/-! The rest of the region procedure on one molecule: initial regions, the queue of covered
nodes, the member lists and the output; and the statement about the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## The frame of the whole procedure -/

theorem CFrame.reg {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : CFrame n H0 T wp σ σ') (hH : 128 ≤ H0) (hwp : 128 ≤ wp) {a : ℕ}
    (ha : a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ (90 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega) (by omega)

/-! ## Initial regions -/

/-! ## The queue of covered nodes -/

/-! ## Member lists -/

end
end MinDegST.Reg
end

section
/-! The output of the regions of one molecule, and the specification of the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem Seg.congr {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Member lists -/

/-! ## Output -/

/-! ## The whole procedure -/

end
end MinDegST.Reg
end

section
/-! Building the adjacency lists from the input, and the final output block. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Adjacency lists of an edge list -/

theorem eadj_snoc (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : eadj (es ++ [e]) = addEdge (eadj es) e := by
  simp [eadj]

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem Seg.get {σ : Regs} {a x p : ℕ} {I pre post : List ℕ} (h : Seg σ a I)
    (e : I = pre ++ x :: post) (hp : p = a + pre.length) : σ p = (x : ℤ) := by
  subst e hp
  rw [h pre.length (by simp)]
  simp

/-! ## Pushing onto a list -/

theorem push_raw {V : ℕ} {σ : Regs} {h w free : ℕ} (h80 : σ 80 = (h : ℤ)) (h81 : σ 81 = (w : ℤ))
    (h21 : σ 21 = (free : ℤ)) (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hh : 128 ≤ h) (hhf : h < free)
    (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ σ' free = (w : ℤ) ∧ σ' (free + 1) = σ h ∧
      σ' h = (free : ℤ) ∧ σ' 21 = ((free + 2 : ℕ) : ℤ) ∧
      (∀ a, a ≠ 21 → a ≠ 82 → a ≠ 83 → a ≠ free → a ≠ free + 1 → a ≠ h → σ' a = σ a)) := by
  unfold push
  refine r_seq (r_storeN free (w : ℤ) h21 h81 ?_)
  refine r_seq (r_addN free 1 (by simp (disch := omega) only [update_of_ne, h21])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN h (σ h) (by simp (disch := omega) only [update_of_ne, h80])
    (by simp (disch := omega) only [update_of_ne]) ?_)
  refine r_seq (r_storeN (free + 1) (σ h) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_storeN h (free : ℤ) (by simp (disch := omega) only [update_of_ne, h80])
    (by simp (disch := omega) only [update_of_ne, h21]) ?_)
  refine r_addN (free + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
  refine ⟨rfl, ?_, ?_, ?_, by rw [update_self], ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · intro a h1 h2 h3' h4 h5 h6
    simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3', update_of_ne h4,
      update_of_ne h5, update_of_ne h6]

/-- The two families of lists in memory: `g` (graph) with heads at `H0`, `f` (forest) with heads
at `H0 + n`, in the heap `[H0 + 15n + 8, free)`. -/
structure Heap (n H0 free : ℕ) (g f : ℕ → List ℕ) (σ : Regs) : Prop where
  r21 : σ 21 = (free : ℤ)
  lo : H0 + 15 * n + 8 ≤ free
  g : ∀ v < n, LList σ (H0 + 15 * n + 8) free (σ (H0 + v)) (g v)
  f : ∀ v < n, LList σ (H0 + 15 * n + 8) free (σ (H0 + n + v)) (f v)

theorem Heap.frame {n H0 free : ℕ} {g f : ℕ → List ℕ} {σ σ' : Regs} (h : Heap n H0 free g f σ)
    (e21 : σ' 21 = σ 21)
    (e : ∀ a, (H0 ≤ a ∧ a < H0 + 2 * n) ∨ (H0 + 15 * n + 8 ≤ a ∧ a < free) → σ' a = σ a) :
    Heap n H0 free g f σ' where
  r21 := by rw [e21]; exact h.r21
  lo := h.lo
  g v hv := by
    rw [e _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a h1 h2 => e a (by omega))
  f v hv := by
    rw [e _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a h1 h2 => e a (by omega))

/-- Only registers `21, 80 … 83`, the list heads and the heap change. -/
def HFrame (n H0 free : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 80 ∨ 84 ≤ a) → (a < H0 ∨ H0 + 2 * n ≤ a) → a < free → σ' a = σ a

theorem pushG_spec {V n H0 free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {x w : ℕ} (hx : x < n) (h80 : σ 80 = ((H0 + x : ℕ) : ℤ)) (h81 : σ 81 = (w : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hH : 128 ≤ H0) (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ Heap n H0 (free + 2) (add1 g x w) f σ' ∧
      HFrame n H0 free σ σ' ∧ σ' 80 = σ 80) := by
  have hlo := h.lo
  refine r_mono (push_raw h80 h81 h.r21 h3 (by omega) (by omega) hV) ?_
  rintro t σ' ⟨ht, e1, e2, e3, e4, e⟩
  have eold : ∀ a, H0 + 15 * n + 8 ≤ a → a < free → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ehead : ∀ a, H0 ≤ a → a < H0 + 2 * n → a ≠ H0 + x → σ' a = σ a := fun a h1 h2 h3' =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) h3'
  refine ⟨ht, ⟨e4, by omega, fun v hv => ?_, fun v hv => ?_⟩, fun a h1 h2 h3' h4 =>
    e a h1 (by omega) (by omega) (by omega) (by omega) (by omega),
    e 80 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · by_cases hvx : v = x
    · subst hvx
      rw [add1, update_self, e3]
      refine ⟨free, rfl, hlo, le_rfl, e1, ?_⟩
      rw [e2]
      exact (h.g v hv).mono (by omega) eold
    · rw [add1, update_of_ne hvx, ehead _ (by omega) (by omega) (by omega)]
      exact (h.g v hv).mono (by omega) eold
  · rw [ehead _ (by omega) (by omega) (by omega)]
    exact (h.f v hv).mono (by omega) eold

theorem pushF_spec {V n H0 free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {x w : ℕ} (hx : x < n) (h80 : σ 80 = ((H0 + n + x : ℕ) : ℤ)) (h81 : σ 81 = (w : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hH : 128 ≤ H0) (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ Heap n H0 (free + 2) g (add1 f x w) σ' ∧
      HFrame n H0 free σ σ' ∧ σ' 80 = σ 80) := by
  have hlo := h.lo
  refine r_mono (push_raw h80 h81 h.r21 h3 (by omega) (by omega) hV) ?_
  rintro t σ' ⟨ht, e1, e2, e3, e4, e⟩
  have eold : ∀ a, H0 + 15 * n + 8 ≤ a → a < free → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ehead : ∀ a, H0 ≤ a → a < H0 + 2 * n → a ≠ H0 + n + x → σ' a = σ a := fun a h1 h2 h3' =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) h3'
  refine ⟨ht, ⟨e4, by omega, fun v hv => ?_, fun v hv => ?_⟩, fun a h1 h2 h3' h4 =>
    e a h1 (by omega) (by omega) (by omega) (by omega) (by omega),
    e 80 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rw [ehead _ (by omega) (by omega) (by omega)]
    exact (h.g v hv).mono (by omega) eold
  · by_cases hvx : v = x
    · subst hvx
      rw [add1, update_self, e3]
      refine ⟨free, rfl, hlo, le_rfl, e1, ?_⟩
      rw [e2]
      exact (h.f v hv).mono (by omega) eold
    · rw [add1, update_of_ne hvx, ehead _ (by omega) (by omega) (by omega)]
      exact (h.f v hv).mono (by omega) eold

/-! ## Reading edges -/

/-- Registers `1 … 20` and `22 … 26` and the input are not touched by the parsing loops. -/
theorem fedge_spec {V n H0 free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {a b p : ℕ} (ha : a < n) (hb : b < n) (h27 : σ 27 = (p : ℤ)) (e1 : σ p = (a : ℤ))
    (e2 : σ (p + 1) = (b : ℤ)) (hp : 128 ≤ p) (hpH : p + 2 ≤ H0)
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h6 : σ 6 = ((H0 + n : ℕ) : ℤ)) (hH : 128 ≤ H0)
    (hV : free + 4 ≤ V) :
    Runs V fedge σ (fun t σ' => t = 20 ∧ Heap n H0 (free + 4) g (addEdge f (a, b)) σ' ∧
      σ' 27 = ((p + 2 : ℕ) : ℤ) ∧ σ' 33 = (a : ℤ) ∧ σ' 34 = (b : ℤ) ∧
      (∀ x, x ≠ 21 → x ≠ 27 → x ≠ 33 → x ≠ 34 → (x < 80 ∨ 84 ≤ x) →
        (x < H0 ∨ H0 + 2 * n ≤ x) → x < free → σ' x = σ x)) := by
  have hlo := h.lo
  have hpV : p + 2 ≤ V := by omega
  unfold fedge
  refine r_seq (r_loadN p (a : ℤ) h27 e1 ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (b : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) a (by simp (disch := omega) only [update_of_ne, h6])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update σ 33 (a : ℤ)) 27
      ((p + 1 : ℕ) : ℤ)) 34 (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + n + a : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have e34 : τ 34 = (b : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  rw [e34]
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update τ 81 (b : ℤ) := ⟨_, rfl⟩
  rw [← hτ1]
  have k1 : ∀ x, x ≠ 27 → x ≠ 33 → x ≠ 34 → x ≠ 80 → x ≠ 81 → τ1 x = σ x := by
    intro x x1 x2 x3 x4 x5
    rw [hτ1, hτ]
    simp only [update_of_ne x1, update_of_ne x2, update_of_ne x3, update_of_ne x4,
      update_of_ne x5]
  have h1 : Heap n H0 free g f τ1 :=
    h.frame (k1 21 (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun x hx => k1 x (by omega) (by omega) (by omega) (by omega) (by omega))
  have t33 : τ1 33 = (a : ℤ) := by
    rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t34 : τ1 34 = (b : ℤ) := by rw [hτ1, update_of_ne (by omega)]; exact e34
  have t27 : τ1 27 = ((p + 2 : ℕ) : ℤ) := by
    rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mono (pushF_spec h1 (x := a) (w := b) ha
    (by rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ1, update_self])
    (by rw [k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3) hH
    (by omega)) ?_)
  rintro t σ2 ⟨ht, h2, f2, _⟩
  have f2' : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free →
      σ2 x = τ1 x := f2
  have r6 : σ2 6 = ((H0 + n : ℕ) : ℤ) := by
    rw [f2' 6 (by omega) (by omega) (by omega) (by omega),
      k1 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h6
  have r34 : σ2 34 = (b : ℤ) := by
    rw [f2' 34 (by omega) (by omega) (by omega) (by omega)]; exact t34
  have r33 : σ2 33 = (a : ℤ) := by
    rw [f2' 33 (by omega) (by omega) (by omega) (by omega)]; exact t33
  have r3 : σ2 3 = ((1 : ℕ) : ℤ) := by
    rw [f2' 3 (by omega) (by omega) (by omega) (by omega),
      k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
  refine r_seq (r_addN (H0 + n) b r6 r34 (by omega) ?_)
  refine r_seq (r_copy ?_)
  have e33 : (update σ2 80 ((H0 + n + b : ℕ) : ℤ)) 33 = (a : ℤ) := by
    rw [update_of_ne (by omega)]; exact r33
  rw [e33]
  obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update σ2 80 ((H0 + n + b : ℕ) : ℤ)) 81 (a : ℤ) :=
    ⟨_, rfl⟩
  rw [← hτ3]
  have k3 : ∀ x, x ≠ 80 → x ≠ 81 → τ3 x = σ2 x := by
    intro x x1 x2
    rw [hτ3, update_of_ne x2, update_of_ne x1]
  have h3' : Heap n H0 (free + 2) g (add1 f a b) τ3 :=
    h2.frame (k3 21 (by omega) (by omega)) (fun x hx => k3 x (by omega) (by omega))
  refine r_mono (pushF_spec h3' (x := b) (w := a) hb
    (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ3, update_self])
    (by rw [k3 3 (by omega) (by omega)]; exact r3) hH (by omega)) ?_
  rintro t2 σ4 ⟨ht2, h4, f4, _⟩
  have f4' : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free + 2 →
      σ4 x = τ3 x := f4
  have keep : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free →
      σ4 x = τ1 x := fun x x1 x2 x3 x4 => by
    rw [f4' x x1 x2 x3 (by omega), k3 x (by omega) (by omega), f2' x x1 x2 x3 x4]
  refine ⟨by omega, h4, ?_, ?_, ?_, ?_⟩
  · rw [keep 27 (by omega) (by omega) (by omega) (by omega)]; exact t27
  · rw [keep 33 (by omega) (by omega) (by omega) (by omega)]; exact t33
  · rw [keep 34 (by omega) (by omega) (by omega) (by omega)]; exact t34
  · intro x x1 x2 x3 x4 x5 x6 x7
    rw [keep x x1 x5 x6 x7]
    exact k1 x x2 x3 x4 (by omega) (by omega)

/-! ## Set-up and output -/

theorem setup_spec {V n B L : ℕ} {σ : Regs} (h0 : σ 0 = (L : ℤ)) (h1 : σ 1 = (B : ℤ))
    (hn : σ (B + 1) = (n : ℤ)) (hB : 128 ≤ B) (hV : B + L + 32 + 16 * n + 100 ≤ V)
    {H0 : ℕ} (hH0 : H0 = B + L + 32) :
    Runs V setup σ (fun t σ' => t ≤ 40 ∧ (∀ k : ℕ, ∀ τ : Regs, τ 24 = (k : ℤ) → (∀ a, a < 20 → τ a = σ' a) → Const n H0 k τ) ∧
      σ' 21 = ((H0 + 15 * n + 8 : ℕ) : ℤ) ∧ σ' 22 = ((H0 + 13 * n + 2 : ℕ) : ℤ) ∧
      σ' 23 = ((0 : ℕ) : ℤ) ∧ σ' 1 = (B : ℤ) ∧ (∀ a, 26 ≤ a → σ' a = σ a)) := by
  unfold setup
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, h1])
    (by simp (disch := omega) only [update_of_ne, update_self]; simp) (by omega) ?_)
  refine r_seq (r_loadN (B + 1) (n : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, hn]) ?_)
  refine r_seq (r_addN B L (by simp (disch := omega) only [update_of_ne, h1])
    (by simp (disch := omega) only [update_of_ne, h0]) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (B + L) 32 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; simp) (by omega) ?_)
  rw [← hH0]
  refine r_seq (r_copy ?_)
  simp only [update_self]
  refine r_seq (r_addN H0 n (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n + n + n) 8
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n) 2
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_const (by simp) ?_
  refine ⟨by omega, fun k τ hk e => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals first
      | exact hk
      | (rw [e _ (by omega)]
         simp (disch := omega) only [update_of_ne, update_self]
         try first
          | rfl
          | (congr 1 <;> omega)
          | simp)
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega
  · simp (disch := omega) only [update_self]; simp
  · simp (disch := omega) only [update_of_ne, h1]
  · intro a ha
    simp (disch := omega) only [update_of_ne]

theorem finish_spec {V n H0 wp c : ℕ} {σ : Regs} (h18 : σ 18 = ((H0 + 13 * n : ℕ) : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h22 : σ 22 = (wp : ℤ)) (h23 : σ 23 = (c : ℤ))
    (hwp : H0 + 13 * n + 2 ≤ wp) (hH : 128 ≤ H0) (hV : wp ≤ V) :
    Runs V finish σ (fun t σ' => t = 6 ∧ σ' 1 = ((H0 + 13 * n : ℕ) : ℤ) ∧
      σ' (H0 + 13 * n) = ((wp - (H0 + 13 * n) - 1 : ℕ) : ℤ) ∧
      σ' (H0 + 13 * n + 1) = (c : ℤ) ∧
      (∀ a, a ≠ 1 → a ≠ 30 → a ≠ 31 → a ≠ H0 + 13 * n → a ≠ H0 + 13 * n + 1 → σ' a = σ a)) := by
  obtain ⟨O, hO⟩ : ∃ O, O = H0 + 13 * n := ⟨_, rfl⟩
  rw [← hO] at h18 hwp ⊢
  unfold finish
  refine r_seq (r_addN O 1 h18 h3 (by omega) ?_)
  refine r_seq (r_storeN (O + 1) (c : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h23]) ?_)
  refine r_seq (r_subN wp O (by simp (disch := omega) only [update_of_ne, h22])
    (by simp (disch := omega) only [update_of_ne, h18]) (by omega) hV ?_)
  refine r_seq (r_subN (wp - O) 1 (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) (by omega) ?_)
  refine r_seq (r_storeN O ((wp - O - 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, h18]) (update_self ..) ?_)
  refine r_copy ?_
  have e18 : (update (update (update (update (update σ 30 ((O + 1 : ℕ) : ℤ)) (O + 1) (c : ℤ)) 31
      ((wp - O : ℕ) : ℤ)) 31 ((wp - O - 1 : ℕ) : ℤ)) O ((wp - O - 1 : ℕ) : ℤ)) 18 = (O : ℤ) := by
    simp (disch := omega) only [update_of_ne, h18]
  rw [e18]
  refine ⟨rfl, update_self .., ?_, ?_, ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · intro a a1 a2 a3 a4 a5
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5]

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem outcome_congr {adj adj' : ℕ → List ℕ} (h : ∀ x y, y ∈ adj x ↔ y ∈ adj' x)
    {path : ℕ → ℕ → Finset ℕ} {Q0 Q : Finset (Finset ℕ)} (o : Outcome adj path Q0 Q) :
    Outcome adj' path Q0 Q := by
  have e : Step adj path = Step adj' path := by
    funext A B
    refine propext ⟨?_, ?_⟩
    · rintro ⟨x, y, R1, R2, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨x, y, R1, R2, h1, h2, h3, h4, h5, (h x y).1 h6, h7⟩
    · rintro ⟨x, y, R1, R2, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨x, y, R1, R2, h1, h2, h3, h4, h5, (h x y).2 h6, h7⟩
  refine ⟨e ▸ o.1, fun x y R1 R2 h1 h2 h3 h4 h5 => o.2 x y R1 R2 h1 h2 h3 h4 ((h x y).2 h5)⟩

theorem sum_eadj_le (es : List (ℕ × ℕ)) (T : Finset ℕ) :
    ∑ v ∈ T, (eadj es v).length ≤ 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x w : ℕ),
        ∑ v ∈ T, (add1 g x w v).length ≤ (∑ v ∈ T, (g v).length) + 1 := by
      intro g x w
      have : ∀ v ∈ T, (add1 g x w v).length = (g v).length + (if v = x then 1 else 0) := by
        intro v _
        by_cases h : v = x
        · subst h; simp [add1]
        · simp [add1, h]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      split_ifs <;> omega
    rw [eadj_snoc, List.length_append, List.length_singleton]
    unfold addEdge
    have h1 := step (add1 (eadj es) e.1 e.2) e.2 e.1
    have h2 := step (eadj es) e.1 e.2
    omega

/-! ## The input -/

/-- Registers outside the parsing temporaries, the list heads, the degree array and the heap are
unchanged. -/
def PKeep (n H0 : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 24 ∨ 40 ≤ a) → (a < 80 ∨ 84 ≤ a) → (a < H0 ∨ H0 + 3 * n ≤ a) →
    a < H0 + 15 * n + 8 → σ' a = σ a

theorem PKeep.refl (n H0 : ℕ) (σ : Regs) : PKeep n H0 σ σ := fun _ _ _ _ _ _ => rfl

theorem PKeep.trans {n H0 : ℕ} {σ σ₁ σ₂ : Regs} (h1 : PKeep n H0 σ σ₁) (h2 : PKeep n H0 σ₁ σ₂) :
    PKeep n H0 σ σ₂ := fun a x y z w u => (h2 a x y z w u).trans (h1 a x y z w u)

section
variable {V n H0 B Len : ℕ}

/-- Facts about the layout during parsing. -/
structure Lay (V n H0 B Len : ℕ) (I : List ℕ) (σ : Regs) : Prop where
  base : 128 ≤ B
  h0 : H0 = B + Len + 32
  bound : H0 + 16 * n + 2 * Len + 100 ≤ V
  len : I.length = Len
  seg : Seg σ (B + 1) I
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r5 : σ 5 = (H0 : ℤ)
  r6 : σ 6 = ((H0 + n : ℕ) : ℤ)
  r7 : σ 7 = ((H0 + 2 * n : ℕ) : ℤ)

theorem Lay.keep {I : List ℕ} {σ σ' : Regs} (h : Lay V n H0 B Len I σ) (k : PKeep n H0 σ σ') :
    Lay V n H0 B Len I σ' where
  base := h.base
  h0 := h.h0
  bound := h.bound
  len := h.len
  seg := h.seg.congr (fun b h1 h2 => by
    have := h.h0
    have := h.base
    have := h.len
    exact k b (by omega) (by omega) (by omega) (by omega) (by omega))
  r3 := by
    have := h.h0; have := h.base
    rw [k 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r3
  r5 := by
    have := h.h0; have := h.base
    rw [k 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r5
  r6 := by
    have := h.h0; have := h.base
    rw [k 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r6
  r7 := by
    have := h.h0; have := h.base
    rw [k 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r7

/-! ## Node records -/

theorem rec_spec {I pre post nbv : List ℕ} {v d free : ℕ} {g f : ℕ → List ℕ} {σ : Regs}
    (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ (v :: d :: nbv.length :: nbv) ++ post)
    (hv : v < n) (hg : g v = []) (heap : Heap n H0 free g f σ)
    (hfree : free + 2 * nbv.length ≤ H0 + 15 * n + 8 + 2 * Len) {i0 : ℕ} (hi0 : i0 ≤ Len)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = (i0 : ℤ)) :
    Runs V recBody σ (fun t σ' => t ≤ 20 * nbv.length + 20 ∧ PKeep n H0 σ σ' ∧
      Heap n H0 (free + 2 * nbv.length) (update g v nbv.reverse) f σ' ∧
      σ' (H0 + 2 * n + v) = (d : ℤ) ∧
      (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → a ≠ H0 + 2 * n + v → σ' a = σ a) ∧
      σ' 27 = ((B + 1 + pre.length + 3 + nbv.length : ℕ) : ℤ) ∧ σ' 28 = ((i0 + 1 : ℕ) : ℤ) ∧
      σ' 25 = σ 25 ∧ σ' 26 = σ 26 ∧ σ' 24 = σ 24) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : pre.length + 3 + nbv.length ≤ Len := by
    rw [← hlen, hI]
    simp only [List.length_append, List.length_cons]
    omega
  obtain ⟨p, hp⟩ : ∃ p, p = B + 1 + pre.length := ⟨_, rfl⟩
  rw [← hp] at h27 ⊢
  have ev : σ p = (v : ℤ) :=
    lay.seg.get (pre := pre) (post := d :: nbv.length :: nbv ++ post) (by rw [hI]; simp) hp
  have ed : σ (p + 1) = (d : ℤ) :=
    lay.seg.get (pre := pre ++ [v]) (post := nbv.length :: nbv ++ post) (by rw [hI]; simp)
      (by rw [List.length_append, List.length_singleton]; omega)
  have el : σ (p + 2) = (nbv.length : ℤ) :=
    lay.seg.get (pre := pre ++ [v, d]) (post := nbv ++ post) (by rw [hI]; simp)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have enb : ∀ i (hi : i < nbv.length), σ (p + 3 + i) = ((nbv[i]'hi) : ℤ) := by
    intro i hi
    refine lay.seg.get (pre := pre ++ [v, d, nbv.length] ++ nbv.take i)
      (post := nbv.drop (i + 1) ++ post) ?_ ?_
    · have e : nbv = nbv.take i ++ nbv[i] :: nbv.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
      have e' : pre ++ [v, d, nbv.length] ++ nbv.take i ++ nbv[i] :: (nbv.drop (i + 1) ++ post)
          = pre ++ (v :: d :: nbv.length :: (nbv.take i ++ nbv[i] :: nbv.drop (i + 1))) ++ post := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hI, e', ← e]
    · simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
      omega
  have h3 := lay.r3
  have h7 := lay.r7
  have h5 := lay.r5
  have hd : d ≤ V ∨ True := Or.inr trivial
  unfold recBody
  refine r_seq (r_loadN p (v : ℤ) h27 ev ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (d : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, ed]) ?_)
  refine r_seq (r_addN (H0 + 2 * n) v (by simp (disch := omega) only [update_of_ne, h7])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 2 * n + v) (d : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1 + 1) (nbv.length : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne]; exact el) ?_)
  refine r_seq (r_addN (p + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_addN H0 v (by simp (disch := omega) only [update_of_ne, h5])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update (update (update (update (update (update (update
      (update (update σ 33 (v : ℤ)) 34 ((p + 1 : ℕ) : ℤ)) 35 (d : ℤ)) 36
      ((H0 + 2 * n + v : ℕ) : ℤ)) (H0 + 2 * n + v) (d : ℤ)) 34 ((p + 1 + 1 : ℕ) : ℤ)) 37
      (nbv.length : ℤ)) 38 ((p + 1 + 1 + 1 : ℕ) : ℤ)) 39 0) 80 ((H0 + v : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, (a < 33 ∨ (40 ≤ a ∧ a ≠ 80)) → a ≠ H0 + 2 * n + v → σ1 a = σ a := by
    intro a ha ha'
    rw [hσ1]
    simp (disch := omega) only [update_of_ne]
  have k1s : PKeep n H0 σ σ1 := fun a x1 x2 x3 x4 x5 => k1 a (by omega) (by omega)
  have heap1 : Heap n H0 free g f σ1 := by
    have := heap.lo
    exact heap.frame (k1 21 (by omega) (by omega)) (fun a ha => k1 a (by omega) (by omega))
  have lay1 := lay.keep k1s
  have q38 : σ1 38 = ((p + 3 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q39 : σ1 39 = 0 := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q37 : σ1 37 = (nbv.length : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q80 : σ1 80 = ((H0 + v : ℕ) : ℤ) := by rw [hσ1, update_self]
  have qd : σ1 (H0 + 2 * n + v) = (d : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  -- the neighbours
  have hloop : Runs V (.whilelt 39 37 nbrBody) σ1 (fun t σ' => t ≤ nbv.length * 15 + 1 ∧
      PKeep n H0 σ σ' ∧ Heap n H0 (free + 2 * nbv.length) (update g v nbv.reverse) f σ' ∧
      σ' 38 = ((p + 3 + nbv.length : ℕ) : ℤ) ∧
      (∀ a, (a < 38 ∨ (40 ≤ a ∧ a < 80)) ∨ (H0 + 2 * n ≤ a ∧ a < H0 + 3 * n) → a ≠ 21 →
        σ' a = σ1 a)) := by
    refine r_count (c := 13) (N := nbv.length) (fun i τ => i ≤ nbv.length ∧ PKeep n H0 σ τ ∧
      Heap n H0 (free + 2 * i) (update g v (nbv.take i).reverse) f τ ∧
      τ 38 = ((p + 3 + i : ℕ) : ℤ) ∧ τ 80 = ((H0 + v : ℕ) : ℤ) ∧
      (∀ a, (a < 38 ∨ (40 ≤ a ∧ a < 80)) ∨ (H0 + 2 * n ≤ a ∧ a < H0 + 3 * n) → a ≠ 21 →
        τ a = σ1 a)) ?_ q39 q37 ?_ ?_
    · refine ⟨by omega, k1s, ?_, by simpa using q38, q80, fun _ _ _ => rfl⟩
      have : update g v (nbv.take 0).reverse = g := by
        rw [List.take_zero, List.reverse_nil, ← hg, update_eq_self]
      rw [this]; simpa using heap1
    · rintro i hi τ ⟨_, kτ, hτ, t38, t80, e⟩ t39 t37
      have layτ := lay.keep kτ
      have ei : τ (p + 3 + i) = ((nbv[i]'hi) : ℤ) := by
        rw [kτ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact enb i hi
      unfold nbrBody
      refine r_seq (r_loadN (p + 3 + i) ((nbv[i]'hi) : ℤ) t38 ei ?_)
      obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update τ 81 ((nbv[i]'hi) : ℤ) := ⟨_, rfl⟩
      rw [← hτ1]
      have e1 : ∀ a, a ≠ 81 → τ1 a = τ a := fun a ha => by rw [hτ1, update_of_ne ha]
      have hτ1h : Heap n H0 (free + 2 * i) (update g v (nbv.take i).reverse) f τ1 := by
        have := hτ.lo
        exact hτ.frame (e1 21 (by omega)) (fun a ha => e1 a (by omega))
      refine r_seq (r_mono (pushG_spec hτ1h hv (w := nbv[i]'hi)
        (by rw [e1 80 (by omega)]; exact t80) (by rw [hτ1, update_self])
        (by rw [e1 3 (by omega)]; exact layτ.r3) (by omega) (by omega)) ?_)
      rintro t τ2 ⟨ht, h2, f2, h80⟩
      have f2' : ∀ a, a ≠ 21 → (a < 80 ∨ 84 ≤ a) → (a < H0 ∨ H0 + 2 * n ≤ a) → a < free + 2 * i →
          τ2 a = τ1 a := f2
      have hlo := hτ.lo
      have hlo0 := heap.lo
      have t38' : τ2 38 = ((p + 3 + i : ℕ) : ℤ) := by
        rw [f2' 38 (by omega) (by omega) (by omega) (by omega), e1 38 (by omega)]; exact t38
      have t39' : τ2 39 = (i : ℤ) := by
        rw [f2' 39 (by omega) (by omega) (by omega) (by omega), e1 39 (by omega)]; exact t39
      have t37' : τ2 37 = (nbv.length : ℤ) := by
        rw [f2' 37 (by omega) (by omega) (by omega) (by omega), e1 37 (by omega)]; exact t37
      have t3' : τ2 3 = ((1 : ℕ) : ℤ) := by
        rw [f2' 3 (by omega) (by omega) (by omega) (by omega), e1 3 (by omega)]; exact layτ.r3
      have t80' : τ2 80 = ((H0 + v : ℕ) : ℤ) := by
        rw [h80, e1 80 (by omega)]; exact t80
      refine r_seq (r_addN (p + 3 + i) 1 t38' t3' (by omega) ?_)
      refine r_addN i 1 (by simp (disch := omega) only [update_of_ne, t39'])
        (by simp (disch := omega) only [update_of_ne, t3']) (by omega) ?_
      obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update τ2 38 ((p + 3 + i + 1 : ℕ) : ℤ)) 39
          ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
      rw [← hτ3]
      have e3 : ∀ a, a ≠ 38 → a ≠ 39 → τ3 a = τ2 a := fun a h1 h2' => by
        rw [hτ3, update_of_ne h2', update_of_ne h1]
      refine ⟨by omega, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, by rw [hτ3, update_self],
        by rw [e3 37 (by omega) (by omega)]; exact t37'⟩
      · intro a x1 x2 x3 x4 x5
        rw [e3 a (by omega) (by omega), f2' a x1 x3 (by omega) (by omega), e1 a (by omega)]
        exact kτ a x1 x2 x3 x4 x5
      · have e : add1 (update g v (nbv.take i).reverse) v (nbv[i]'hi)
            = update g v (nbv.take (i + 1)).reverse := by
          unfold add1
          rw [update_self, update_idem, List.take_succ_eq_append_getElem hi, List.reverse_append]
          rfl
        rw [show free + 2 * (i + 1) = free + 2 * i + 2 by omega, ← e]
        refine h2.frame (e3 21 (by omega) (by omega)) (fun a ha => e3 a (by omega) (by omega))
      · rw [hτ3]
        simp (disch := omega) only [update_of_ne, update_self]
        congr 1
      · rw [e3 80 (by omega) (by omega)]; exact t80'
      · intro a ha ha'
        rw [e3 a (by omega) (by omega), f2' a ha' (by omega) (by omega) (by omega),
          e1 a (by omega)]
        exact e a ha ha'
    · rintro t τ ht ⟨_, kτ, hτ, t38, _, e⟩ _ _
      rw [List.take_length] at hτ
      exact ⟨by omega, kτ, hτ, t38, e⟩
  refine r_seq (r_mono hloop ?_)
  rintro t τ ⟨ht, kτ, hτ, t38, e⟩
  refine r_seq (r_copy ?_)
  rw [t38]
  have t28 : (update τ 27 ((p + 3 + nbv.length : ℕ) : ℤ)) 28 = (i0 : ℤ) := by
    rw [update_of_ne (by omega), e 28 (by omega) (by omega), k1 28 (by omega) (by omega)]
    exact h28
  have t3 : (update τ 27 ((p + 3 + nbv.length : ℕ) : ℤ)) 3 = ((1 : ℕ) : ℤ) := by
    rw [update_of_ne (by omega), e 3 (by omega) (by omega)]; exact lay1.r3
  refine r_addN i0 1 t28 t3 (by omega) ?_
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = update (update τ 27 ((p + 3 + nbv.length : ℕ) : ℤ)) 28
      ((i0 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ']
  have e' : ∀ a, a ≠ 27 → a ≠ 28 → τ' a = τ a := fun a h1 h2 => by
    rw [hτ', update_of_ne h2, update_of_ne h1]
  have hlo0 := heap.lo
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by rw [hτ', update_self], ?_, ?_, ?_⟩
  · intro a x1 x2 x3 x4 x5
    rw [e' a (by omega) (by omega)]; exact kτ a x1 x2 x3 x4 x5
  · exact hτ.frame (e' 21 (by omega) (by omega)) (fun a ha => e' a (by omega) (by omega))
  · rw [e' _ (by omega) (by omega), e _ (by omega) (by omega)]; exact qd
  · intro a h1 h2 h3'
    rw [e' a (by omega) (by omega), e a (by omega) (by omega), k1 a (by omega) h3']
  · rw [hτ']
    simp (disch := omega) only [update_of_ne, update_self]
  · rw [e' 25 (by omega) (by omega), e 25 (by omega) (by omega), k1 25 (by omega) (by omega)]
  · rw [e' 26 (by omega) (by omega), e 26 (by omega) (by omega), k1 26 (by omega) (by omega)]
  · rw [e' 24 (by omega) (by omega), e 24 (by omega) (by omega), k1 24 (by omega) (by omega)]

/-! ## The forest edges -/

theorem fedges_spec {I pre post : List ℕ} {es : List (ℕ × ℕ)} {free : ℕ} {g : ℕ → List ℕ}
    {σ : Regs} (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ pairs es ++ post)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (heap : Heap n H0 free g (fun _ => []) σ)
    (hfree : free + 4 * es.length ≤ H0 + 15 * n + 8 + 2 * Len)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = 0)
    (h26 : σ 26 = (es.length : ℤ)) :
    Runs V (.whilelt 28 26 fedgeBody) σ (fun t σ' => t ≤ es.length * 24 + 1 ∧ PKeep n H0 σ σ' ∧
      (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → σ' a = σ a) ∧
      Heap n H0 (free + 4 * es.length) g (eadj es) σ' ∧
      σ' 27 = ((B + 1 + pre.length + 2 * es.length : ℕ) : ℤ) ∧ σ' 24 = σ 24 ∧ σ' 25 = σ 25) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : pre.length + 2 * es.length ≤ Len := by
    rw [← hlen, hI]
    simp only [List.length_append, pairs_length]
    omega
  refine r_count (c := 22) (N := es.length) (fun i τ => i ≤ es.length ∧ PKeep n H0 σ τ ∧
    (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → τ a = σ a) ∧
    Heap n H0 (free + 4 * i) g (eadj (es.take i)) τ ∧
    τ 27 = ((B + 1 + pre.length + 2 * i : ℕ) : ℤ) ∧ τ 24 = σ 24 ∧ τ 25 = σ 25) ?_
    h28 h26 ?_ ?_
  · refine ⟨by omega, PKeep.refl _ _ _, fun _ _ _ => rfl, ?_, by simpa using h27, rfl, rfl⟩
    simpa [eadj] using heap
  · rintro i hi τ ⟨_, kτ, kd, hτ, t27, t24, t25⟩ t28 t26
    have layτ := lay.keep kτ
    obtain ⟨e, he⟩ : ∃ e, e = es[i]'hi := ⟨_, rfl⟩
    have hemem : e ∈ es := he ▸ List.getElem_mem hi
    obtain ⟨he1, he2⟩ := hes e hemem
    have hsplit : es = es.take i ++ e :: es.drop (i + 1) := by
      rw [he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hI' : I = (pre ++ pairs (es.take i)) ++ e.1 :: e.2 :: (pairs (es.drop (i + 1)) ++ post) := by
      rw [hI]
      conv_lhs => rw [hsplit]
      simp [pairs]
    have hplen : (pre ++ pairs (es.take i)).length = pre.length + 2 * i := by
      rw [List.length_append, pairs_length, List.length_take, Nat.min_eq_left hi.le]
    obtain ⟨p, hp⟩ : ∃ p, p = B + 1 + pre.length + 2 * i := ⟨_, rfl⟩
    rw [← hp] at t27
    have e1 : τ p = (e.1 : ℤ) :=
      layτ.seg.get (pre := pre ++ pairs (es.take i))
        (post := e.2 :: (pairs (es.drop (i + 1)) ++ post)) hI' (by rw [hplen]; omega)
    have e2 : τ (p + 1) = (e.2 : ℤ) :=
      layτ.seg.get (pre := pre ++ pairs (es.take i) ++ [e.1])
        (post := pairs (es.drop (i + 1)) ++ post) (by rw [hI']; simp)
        (by rw [List.length_append, List.length_singleton, hplen]; omega)
    unfold fedgeBody
    have hlo := hτ.lo
    refine r_seq (r_mono (fedge_spec hτ he1 he2 t27 e1 e2 (by omega) (by omega) layτ.r3 layτ.r6
      (by omega) (by omega)) ?_)
    rintro t τ1 ⟨ht, h1, h27', h33, h34, k⟩
    have t28' : τ1 28 = (i : ℤ) := by
      rw [k 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t28
    have t3' : τ1 3 = ((1 : ℕ) : ℤ) := by
      rw [k 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact layτ.r3
    refine r_addN i 1 t28' t3' (by omega) ?_
    obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update τ1 28 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ2]
    have e' : ∀ a, a ≠ 28 → τ2 a = τ1 a := fun a h => by rw [hτ2, update_of_ne h]
    refine ⟨by omega, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hτ2, update_self], ?_⟩
    · intro a x1 x2 x3 x4 x5
      rw [e' a (by omega),
        k a x1 (by omega) (by omega) (by omega) x3 (by omega) (by omega)]
      exact kτ a x1 x2 x3 x4 x5
    · intro a x1 x2
      rw [e' a (by omega), k a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact kd a x1 x2
    · have : eadj (es.take (i + 1)) = addEdge (eadj (es.take i)) (e.1, e.2) := by
        rw [List.take_succ_eq_append_getElem hi, ← he, eadj_snoc]
      rw [this, show free + 4 * (i + 1) = free + 4 * i + 4 by omega]
      exact h1.frame (e' 21 (by omega)) (fun a ha => e' a (by omega))
    · rw [e' 27 (by omega), h27', hp]
      congr 1
    · rw [e' 24 (by omega), k 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t24
    · rw [e' 25 (by omega), k 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t25
    · rw [e' 26 (by omega), k 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t26
  · rintro t τ ht ⟨_, kτ, kd, hτ, t27, t24, t25⟩ _ _
    rw [List.take_length] at hτ
    exact ⟨by omega, kτ, kd, hτ, t27, t24, t25⟩

/-! ## All node records -/

/-- The adjacency lists after the records of the nodes of `l`. -/
def gl (nb : ℕ → List ℕ) (l : List ℕ) : ℕ → List ℕ := fun v => if v ∈ l then (nb v).reverse else []

theorem recs_length (dF : ℕ → ℕ) (nb : ℕ → List ℕ) (l : List ℕ) :
    (l.flatMap (rec1 dF nb)).length = 3 * l.length + (l.map fun v => (nb v).length).sum := by
  induction l with
  | nil => rfl
  | cons v t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons, rec1] at ih ⊢
    omega

theorem recs_spec {k : ℕ} {vs : List ℕ} {dF : ℕ → ℕ} {nb : ℕ → List ℕ} {fs : List (ℕ × ℕ)}
    {σ : Regs} (lay : Lay V n H0 B Len (input1 n k vs dF nb fs) σ) (hvs : vs.Nodup)
    (hvn : ∀ v ∈ vs, v < n)
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ)
    (h27 : σ 27 = ((B + 4 : ℕ) : ℤ)) (h28 : σ 28 = 0) (h26 : σ 26 = (vs.length : ℤ)) :
    Runs V (.whilelt 28 26 recBody) σ (fun t σ' =>
      t ≤ (vs.map fun v => 20 * (nb v).length + 22).sum + 1 ∧ PKeep n H0 σ σ' ∧
      (∀ v ∈ vs, σ' (H0 + 2 * n + v) = (dF v : ℤ)) ∧
      Heap n H0 (H0 + 15 * n + 8 + 2 * (vs.map fun v => (nb v).length).sum) (gl nb vs)
        (fun _ => []) σ' ∧
      σ' 27 = ((B + 4 + (vs.flatMap (rec1 dF nb)).length : ℕ) : ℤ) ∧
      σ' 24 = σ 24 ∧ σ' 25 = σ 25) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hsumle : (vs.flatMap (rec1 dF nb)).length + 4 ≤ Len := by
    rw [← hlen]
    simp only [input1, List.length_append, List.length_cons, List.length_nil]
    omega
  have hvslen : vs.length ≤ Len := by
    have := recs_length dF nb vs
    omega
  refine r_whileP (fun p τ => PKeep n H0 σ τ ∧ ∃ done todo : List ℕ, vs = done ++ todo ∧
      τ 28 = (done.length : ℤ) ∧ τ 26 = (vs.length : ℤ) ∧
      τ 27 = ((B + 4 + (done.flatMap (rec1 dF nb)).length : ℕ) : ℤ) ∧
      (∀ v ∈ done, τ (H0 + 2 * n + v) = (dF v : ℤ)) ∧
      Heap n H0 (H0 + 15 * n + 8 + 2 * (done.map fun v => (nb v).length).sum) (gl nb done)
        (fun _ => []) τ ∧ τ 24 = σ 24 ∧ τ 25 = σ 25 ∧
      (todo.map fun v => 20 * (nb v).length + 22).sum ≤ p)
    ((vs.map fun v => 20 * (nb v).length + 22).sum) ?_ ?_ ?_
  · refine ⟨PKeep.refl _ _ _, [], vs, rfl, by simpa using h28, h26, by simpa using h27, by simp, ?_,
      rfl, rfl, le_rfl⟩
    have : gl nb [] = fun _ => [] := by funext v; simp [gl]
    rw [this]; simpa using heap
  · rintro p τ ⟨kτ, done, todo, hsplit, t28, t26, t27, hd, hτ, t24, t25, hp⟩ hlt
    cases todo with
    | nil =>
      rw [List.append_nil] at hsplit
      rw [t28, t26, hsplit] at hlt
      exact absurd hlt (lt_irrefl _)
    | cons v rest =>
      have hvvs : v ∈ vs := by rw [hsplit]; simp
      have hvdone : v ∉ done := by
        intro h
        have := hsplit ▸ hvs
        exact (List.nodup_append.1 this).2.2 v h v (by simp) rfl
      have layτ := lay.keep kτ
      have hI : input1 n k vs dF nb fs
          = ([n, k, vs.length] ++ done.flatMap (rec1 dF nb)) ++
            (v :: dF v :: (nb v).length :: nb v) ++
            (rest.flatMap (rec1 dF nb) ++ [fs.length] ++ pairs fs) := by
        unfold input1
        conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [hsplit]
        simp [rec1]
      have hsplitlen : (vs.map fun v => (nb v).length).sum
          = (done.map fun v => (nb v).length).sum + (nb v).length +
            (rest.map fun v => (nb v).length).sum := by
        rw [hsplit]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      have hsum2 := recs_length dF nb vs
      have hdl : done.length < vs.length := by
        rw [hsplit, List.length_append, List.length_cons]; omega
      refine r_mono (rec_spec (v := v) (d := dF v) (nbv := nb v) (i0 := done.length) layτ hI
        (hvn v hvvs) (by simp [gl, hvdone]) hτ (by omega) (by omega)
        (by
          rw [t27, List.length_append]
          simp only [List.length_cons, List.length_nil]
          congr 1
          omega) t28) ?_
      rintro t τ' ⟨ht, kk, h', hdv, hdo, h27', h28', h25', h26', h24'⟩
      refine ⟨(rest.map fun v => 20 * (nb v).length + 22).sum,
        ⟨kτ.trans kk, done ++ [v], rest, by rw [hsplit]; simp,
          by rw [h28', List.length_append, List.length_singleton], by rw [h26']; exact t26,
          ?_, ?_, ?_, by rw [h24']; exact t24, by rw [h25']; exact t25, le_rfl⟩, ?_⟩
      · rw [h27']
        congr 1
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, List.length_cons, List.length_nil, rec1]
        omega
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · have hwv : w ≠ v := fun e => hvdone (e ▸ hw)
          have hwn : w < n := hvn w (by rw [hsplit]; exact List.mem_append_left _ hw)
          rw [hdo _ (by omega) (by omega) (by omega)]
          exact hd w hw
        · rw [List.mem_singleton] at hw
          rw [hw]; exact hdv
      · have e1 : update (gl nb done) v (nb v).reverse = gl nb (done ++ [v]) := by
          funext w
          by_cases e : w = v
          · subst e
            simp [gl]
          · rw [update_of_ne e]
            simp [gl, e]
        have e2 : H0 + 15 * n + 8 + 2 * (done.map fun v => (nb v).length).sum + 2 * (nb v).length
            = H0 + 15 * n + 8 + 2 * ((done ++ [v]).map fun v => (nb v).length).sum := by
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil]
          omega
        rw [← e1, ← e2]
        exact h'
      · simp only [List.map_cons, List.sum_cons] at hp
        omega
  · rintro t p τ ⟨kτ, done, todo, hsplit, t28, t26, t27, hd, hτ, t24, t25, hp⟩ hnlt ht
    cases todo with
    | nil =>
      rw [List.append_nil] at hsplit
      subst hsplit
      exact ⟨by omega, kτ, hd, hτ, t27, t24, t25⟩
    | cons v rest =>
      rw [t28, t26, hsplit, List.length_append, List.length_cons] at hnlt
      exact absurd (show (done.length : ℤ) < ((done.length + (rest.length + 1) : ℕ) : ℤ) by
        omega) hnlt

/-! ## Parsing -/

theorem parse1_spec {k r : ℕ} {tl : List ℕ} {vs : List ℕ} {dF : ℕ → ℕ} {nb : ℕ → List ℕ}
    {fs : List (ℕ × ℕ)} {σ : Regs} (lay : Lay V n H0 B Len (input1 n k vs dF nb fs) σ)
    (h1 : σ 1 = (B : ℤ)) (hr : vs = r :: tl) (hvs : vs.Nodup) (hvn : ∀ v ∈ vs, v < n)
    (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ) :
    Runs V parse1 σ (fun t σ' =>
      t ≤ (vs.map fun v => 20 * (nb v).length + 22).sum + 24 * fs.length + 20 ∧
      PKeep n H0 σ σ' ∧ (∀ v ∈ vs, σ' (H0 + 2 * n + v) = (dF v : ℤ)) ∧
      (∃ free, Heap n H0 free (gl nb vs) (eadj fs) σ' ∧
        free ≤ H0 + 15 * n + 8 + 2 * Len) ∧
      σ' 24 = (k : ℤ) ∧ σ' 25 = (r : ℤ)) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have h3 := lay.r3
  have hLen : Len = 4 + (vs.flatMap (rec1 dF nb)).length + 2 * fs.length := by
    rw [← hlen]
    simp only [input1, List.length_append, List.length_cons, List.length_nil, pairs_length]
    omega
  have hrl := recs_length dF nb vs
  have ek : σ (B + 2) = (k : ℤ) :=
    lay.seg.get (pre := [n]) (x := k)
      (post := vs.length :: (vs.flatMap (rec1 dF nb) ++ [fs.length] ++ pairs fs))
      (by simp [input1]) (by simp)
  have evs : σ (B + 3) = (vs.length : ℤ) :=
    lay.seg.get (pre := [n, k]) (x := vs.length)
      (post := vs.flatMap (rec1 dF nb) ++ [fs.length] ++ pairs fs)
      (by simp [input1]) (by simp)
  have er : σ (B + 4) = (r : ℤ) :=
    lay.seg.get (pre := [n, k, vs.length]) (x := r)
      (post := dF r :: (nb r).length :: (nb r ++ tl.flatMap (rec1 dF nb)) ++
        [fs.length] ++ pairs fs)
      (by
        unfold input1
        conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [hr]
        simp [rec1]) (by simp)
  unfold parse1
  refine r_seq (r_addN B 1 h1 h3 (by omega) ?_)
  refine r_seq (r_addN (B + 1) 1 (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 2) (k : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, ek]) ?_)
  refine r_seq (r_addN (B + 2) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 3) (vs.length : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne]; exact evs) ?_)
  refine r_seq (r_addN (B + 3) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 4) (r : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne]; exact er) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update (update (update (update (update (update (update σ
      27 ((B + 1 : ℕ) : ℤ)) 27 ((B + 1 + 1 : ℕ) : ℤ)) 24 (k : ℤ)) 27 ((B + 2 + 1 : ℕ) : ℤ)) 26
      (vs.length : ℤ)) 27 ((B + 3 + 1 : ℕ) : ℤ)) 25 (r : ℤ)) 28 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have e1 : ∀ a, a < 24 ∨ 29 ≤ a → σ1 a = σ a := by
    intro a ha
    rw [hσ1]
    simp (disch := omega) only [update_of_ne]
  have k1 : PKeep n H0 σ σ1 := fun a x1 x2 x3 x4 x5 => e1 a (by omega)
  have heap1 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ1 :=
    heap.frame (e1 21 (by omega)) (fun a ha => e1 a (by omega))
  have q27 : σ1 27 = ((B + 4 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q28 : σ1 28 = 0 := by rw [hσ1, update_self]
  have q26 : σ1 26 = (vs.length : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q24 : σ1 24 = (k : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q25 : σ1 25 = (r : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mono (recs_spec (fs := fs) (lay.keep k1) hvs hvn heap1 q27 q28 q26) ?_)
  rintro t2 σ2 ⟨ht2, k2, hd2, h2, h27, h24, h25⟩
  have lay2 := (lay.keep k1).keep k2
  have enf : σ2 (B + 4 + (vs.flatMap (rec1 dF nb)).length) = (fs.length : ℤ) :=
    lay2.seg.get (pre := [n, k, vs.length] ++ vs.flatMap (rec1 dF nb)) (x := fs.length)
      (post := pairs fs) (by simp [input1])
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨q, hq⟩ : ∃ q, q = B + 4 + (vs.flatMap (rec1 dF nb)).length := ⟨_, rfl⟩
  rw [← hq] at enf h27
  refine r_seq (r_loadN q (fs.length : ℤ) h27 enf ?_)
  refine r_seq (r_addN q 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne]; exact lay2.r3) (by omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = update (update (update σ2 26 (fs.length : ℤ)) 27
      ((q + 1 : ℕ) : ℤ)) 28 0 := ⟨_, rfl⟩
  rw [← hσ3]
  have e3 : ∀ a, a ≠ 26 → a ≠ 27 → a ≠ 28 → σ3 a = σ2 a := by
    intro a x1 x2 x3
    rw [hσ3, update_of_ne x3, update_of_ne x2, update_of_ne x1]
  have k3 : PKeep n H0 σ2 σ3 := fun a x1 x2 x3 x4 x5 => e3 a (by omega) (by omega) (by omega)
  have heap3 := h2.frame (σ' := σ3) (e3 21 (by omega) (by omega) (by omega))
    (fun a ha => by
      have := h2.lo
      exact e3 a (by omega) (by omega) (by omega))
  refine r_mono (fedges_spec (es := fs) (g := gl nb vs)
    (pre := [n, k, vs.length] ++ vs.flatMap (rec1 dF nb) ++ [fs.length]) (post := [])
    (lay2.keep k3) (by simp [input1]) hfs heap3 (by omega)
    (by
      rw [hσ3]
      simp (disch := omega) only [update_of_ne, update_self]
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
    (by rw [hσ3, update_self])
    (by rw [hσ3]; simp (disch := omega) only [update_of_ne, update_self])) ?_
  rintro t4 σ4 ⟨ht4, k4, kd4, h4, _, h424, h425⟩
  refine ⟨by omega, ((k1.trans k2).trans k3).trans k4, ?_, ⟨_, h4, by omega⟩, ?_, ?_⟩
  · intro v hv
    have := hvn v hv
    rw [kd4 _ (by omega) (by omega), e3 _ (by omega) (by omega) (by omega)]
    exact hd2 v hv
  · rw [h424, e3 24 (by omega) (by omega) (by omega), h24]; exact q24
  · rw [h425, e3 25 (by omega) (by omega) (by omega), h25]; exact q25

end

/-! ## The program for one molecule -/

set_option maxHeartbeats 1000000 in
theorem chk_prog1_spec {V n k r : ℕ} {vs : List ℕ} {pr dep dF : ℕ → ℕ} {nb : ℕ → List ℕ}
    {fs : List (ℕ × ℕ)} {path : ℕ → ℕ → Finset ℕ}
    (h : Local n k vs r pr dep dF nb fs path) (I : List ℕ) (hI : I = input1 n k vs dF nb fs)
    (σ : Regs) (h0 : σ 0 = (I.length : ℤ)) (hseg : Seg σ 1 I) (hzero : ∀ a, I.length < a → σ a = 0)
    (hb : Bounded V σ) (hV : 200 * (n + I.length) + 2000 ≤ V) :
    Runs V prog1 σ (fun t σ' =>
      t ≤ 20000 * (Nat.size n + 2) * lsize vs nb fs + 20000 ∧
      ∃ L : List (List ℕ), (∀ R ∈ L, R.Nodup) ∧ (L.map List.toFinset).Nodup ∧
        Outcome nb path (init vs.toFinset (fun v => dF v ≤ k)) (L.map List.toFinset).toFinset ∧
        (∀ R ∈ L, R ≠ [] ∧ ∀ v ∈ R, v < n) ∧
        σ' 0 = ((L.length :: enc L).length : ℤ) ∧ Seg σ' 1 (L.length :: enc L)) := by
  obtain ⟨tl, hr⟩ := h.head
  have hLen4 : 4 ≤ I.length := by
    rw [hI]
    simp only [input1, List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨Len, hLen⟩ : ∃ Len, Len = I.length := ⟨_, rfl⟩
  have hkn := h.k_le
  have hn : σ 1 = (n : ℤ) := by
    have := hseg 0 (by omega)
    simpa [hI, input1] using this
  have hk : σ 2 = (k : ℤ) := by
    have := hseg 1 (by omega)
    simpa [hI, input1] using this
  unfold prog1
  refine r_seq (relocate_spec σ Len k (by omega) (hLen ▸ h0) hk hb (by omega) _ ?_)
  intro t1 σ1 B ht1 hBdef c0 c1 ccopy czero hb1
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = B + Len + 32 := ⟨_, rfl⟩
  have hB : 128 ≤ B := by omega
  have hbound : H0 + 16 * n + 2 * Len + 100 ≤ V := by omega
  have hseg1 : Seg σ1 (B + 1) I := by
    intro i hi
    have e := ccopy (i + 1) (Or.inl (by omega))
    rw [show B + 1 + i = B + (i + 1) by omega, e, Nat.add_comm i 1]
    exact hseg i hi
  have hz : ∀ a, H0 ≤ a → σ1 a = 0 := fun a ha =>
    czero a (by omega) (hzero a (by omega))
  have e1n : σ1 (B + 1) = (n : ℤ) := by
    have e := ccopy 1 (Or.inl (by omega))
    rw [e]; exact hn
  have main : Runs V main1 σ1 (fun t σ' =>
      t ≤ (vs.map fun v => 20 * (nb v).length + 22).sum + 24 * fs.length +
          20 * mc n * wsum vs.toFinset (fun v => (nb v).reverse) (eadj fs) + 120 ∧
      ∃ L : List (List ℕ), (∀ R ∈ L, R.Nodup) ∧ (L.map List.toFinset).Nodup ∧
        Outcome (fun v => (nb v).reverse) path (init vs.toFinset (fun v => dF v ≤ k))
          (L.map List.toFinset).toFinset ∧
        (∀ R ∈ L, R ≠ [] ∧ ∀ v ∈ R, v ∈ vs.toFinset) ∧
        (enc L).length ≤ 2 * vs.toFinset.card ∧ vs.toFinset.card ≤ n ∧
        σ' 1 = ((H0 + 13 * n : ℕ) : ℤ) ∧
        σ' (H0 + 13 * n) = (((L.length :: enc L).length : ℕ) : ℤ) ∧
        Seg σ' (H0 + 13 * n + 1) (L.length :: enc L)) := by
    unfold main1
    refine r_seq (r_mono (setup_spec (n := n) c0 c1 e1n hB (by omega) hH0) ?_)
    rintro t2 σ2 ⟨ht2, hcn, h21, h22, h23, h2_1, k2⟩
    have mem2 : ∀ a, 26 ≤ a → σ2 a = σ1 a := k2
    have hC := hcn 0 (update σ2 24 0) (by rw [update_self]; simp)
      (fun a ha => update_of_ne (by omega) ..)
    have creg : ∀ a, a < 20 → a ≠ 24 → (update σ2 24 0) a = σ2 a :=
      fun a _ ha => update_of_ne ha ..
    have lay2 : Lay V n H0 B Len I σ2 := by
      refine ⟨hB, hH0, hbound, hLen.symm, hseg1.congr (fun b h1 h2 => mem2 b (by omega)),
        ?_, ?_, ?_, ?_⟩
      · rw [← creg 3 (by omega) (by omega)]; exact hC.r3
      · rw [← creg 5 (by omega) (by omega)]; exact hC.r5
      · rw [← creg 6 (by omega) (by omega)]; exact hC.r6
      · rw [← creg 7 (by omega) (by omega)]; exact hC.r7
    have heap2 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ2 := by
      refine ⟨h21, le_rfl, fun v hv => ?_, fun v hv => ?_⟩
      · show σ2 (H0 + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
      · show σ2 (H0 + n + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
    have hfsn : ∀ e ∈ fs, e.1 < n ∧ e.2 < n := fun e he =>
      ⟨h.lt _ (h.fs_mem e he).1, h.lt _ (h.fs_mem e he).2⟩
    subst hI
    refine r_seq (r_mono (parse1_spec lay2 h2_1 hr h.nodup h.lt hfsn heap2) ?_)
    rintro t3 σ3 ⟨ht3, k3, hd3, ⟨free, heap3, hfree⟩, h324, h325⟩
    refine r_seq (r_const (by simp) ?_)
    refine r_seq (r_const (by simp; omega) ?_)
    obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = update (update σ3 26 0) 20 1 := ⟨_, rfl⟩
    rw [← hσ4]
    have e4 : ∀ a, a ≠ 26 → a ≠ 20 → σ4 a = σ3 a := by
      intro a x1 x2
      rw [hσ4, update_of_ne x2, update_of_ne x1]
    -- the molecule
    have hT : ∀ v ∈ vs.toFinset, v ∈ vs := fun v hv => List.mem_toFinset.1 hv
    have hmem4 : ∀ a, H0 + 3 * n ≤ a → a < H0 + 15 * n + 8 → σ4 a = 0 := by
      intro a h1 h2
      rw [e4 a (by omega) (by omega), k3 a (by omega) (by omega) (by omega) (by omega) h2,
        mem2 a (by omega)]
      exact hz a (by omega)
    have kreg : ∀ a, a < 20 → σ4 a = σ2 a := by
      intro a ha
      rw [e4 a (by omega) (by omega)]
      exact k3 a (by omega) (by omega) (by omega) (by omega) (by omega)
    have cn4 : Const n H0 k σ4 :=
      hcn k σ4 (by rw [e4 24 (by omega) (by omega)]; exact h324) kreg
    have M : Mol n H0 V k 1 (H0 + 15 * n + 8) free vs.toFinset r pr dep (fun v => (nb v).reverse)
        (eadj fs) dF path := by
      refine ⟨⟨by omega, by omega, fun v hv => h.lt v (hT v hv), h.tree,
        fun v hv => h.pr_le v (hT v hv), fun v hv => h.dep_le v (hT v hv)⟩, h.path, le_rfl,
        by omega, by omega, by omega, fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw ha => ?_,
        fun v hv => h.fl_nodup v (hT v hv), fun v hv w => ?_, fun v hv w hw => ?_⟩
      · have := h.dF_le v (hT v hv); omega
      · exact h.nb_lt v (hT v hv) w (List.mem_reverse.1 hw)
      · exact List.mem_reverse.2 (h.nb_symm v (hT v hv) w (hT w hw) (List.mem_reverse.1 ha))
      · rw [h.fl_mem v (hT v hv), List.mem_toFinset]
      · rcases (h.fl_mem v (hT v hv) w).1 hw with ⟨hwv, _⟩ | e
        · exact h.lt w hwv
        · have := h.pr_le v (hT v hv); omega
    have S : Stat n H0 k 1 (H0 + 15 * n + 8) free vs.toFinset (fun v => (nb v).reverse) (eadj fs)
        dF σ4 := by
      have heap4 : Heap n H0 free (gl nb vs) (eadj fs) σ4 := by
        refine heap3.frame (e4 21 (by omega) (by omega)) (fun a ha => ?_)
        have := heap3.lo
        exact e4 a (by omega) (by omega)
      refine ⟨cn4, by rw [hσ4, update_self]; simp, fun v hv => ?_,
        fun v hv => heap4.f v (h.lt v (hT v hv)), fun v hv => ?_⟩
      · have := heap4.g v (h.lt v (hT v hv))
        simpa [gl, hT v hv] using this
      · have := h.lt v (hT v hv)
        rw [e4 _ (by omega) (by omega)]
        exact hd3 v (hT v hv)
    have hrv : r ∈ vs := by rw [hr]; simp
    have q25 : σ4 25 = (r : ℤ) := by rw [e4 25 (by omega) (by omega)]; exact h325
    have q26 : σ4 26 = (pr r : ℤ) := by
      rw [h.pr_root, hσ4, update_of_ne (by omega), update_self]; simp
    have q22 : σ4 22 = ((H0 + 13 * n + 2 : ℕ) : ℤ) := by
      rw [e4 22 (by omega) (by omega),
        k3 22 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h22
    have q23 : σ4 23 = ((0 : ℕ) : ℤ) := by
      rw [e4 23 (by omega) (by omega),
        k3 23 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h23
    have hTcard : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup h.nodup
    have hTn : vs.length ≤ n := by
      have := M.inst.card_le
      omega
    refine r_seq (r_mono (core_spec M S q25 q26
      (fun v hv _ e => by
        rw [hmem4 _ (by omega) (by omega)] at e
        exact absurd e (by simp))
      (fun v hv => by
        have := h.lt v (hT v hv)
        exact hmem4 _ (by omega) (by omega))
      (fun v hv => by
        have := h.lt v (hT v hv)
        exact hmem4 _ (by omega) (by omega))
      q22 q23 (by omega) (by omega) (by omega)) ?_)
    rintro t5 σ5 ⟨ht5, f5, _, L, hLnd, hLfs, hout, hLne, henc, hLlen, hLseg, h522, h523⟩
    have creg5 : ∀ a, a < 22 → σ5 a = σ4 a := fun a ha =>
      f5.reg M.inst.base (by omega) (Or.inl ha)
    have r18 : σ5 18 = ((H0 + 13 * n : ℕ) : ℤ) := by rw [creg5 18 (by omega)]; exact cn4.r18
    have r3 : σ5 3 = ((1 : ℕ) : ℤ) := by rw [creg5 3 (by omega)]; exact cn4.r3
    rw [Nat.zero_add] at h523
    refine r_mono (finish_spec r18 r3 h522 h523 (by omega) (by omega) (by omega)) ?_
    rintro t6 σ6 ⟨ht6, h61, h6O, h6c, k6⟩
    refine ⟨by omega, L, hLnd, hLfs, hout, hLne, henc, M.inst.card_le, h61, ?_, ?_⟩
    · rw [h6O, List.length_cons]
      congr 1
      omega
    · intro i hi
      cases i with
      | zero => simpa using h6c
      | succ i =>
        rw [List.length_cons] at hi
        rw [k6 _ (by omega) (by omega) (by omega) (by omega) (by omega), List.getElem_cons_succ,
          show H0 + 13 * n + 1 + (i + 1) = H0 + 13 * n + 2 + i by omega]
        exact hLseg i (by omega)
  refine r_seq (r_mono (r_bounded hb1 main) ?_)
  rintro t2 σ2 ⟨⟨ht2, L, hLnd, hLfs, hout, hLne, henc, hTn, h21, h2O, h2seg⟩, hb2⟩
  have hc : (L.length :: enc L).length = (enc L).length + 1 := rfl
  have hLenv : I.length = Len := hLen.symm
  refine writeOut_spec σ2 (H0 + 13 * n) (L.length :: enc L).length h21 h2O (by omega) (by omega)
    hb2 (by omega) _ ?_
  intro t3 σ3 ht3 o0 oj
  refine ⟨?_, L, hLnd, hLfs, outcome_congr (fun x y => List.mem_reverse) hout, ?_, o0, ?_⟩
  · have hW1 : (vs.map fun v => 20 * (nb v).length + 22).sum
        ≤ 22 * (vs.map fun v => (nb v).length + 1).sum := by
      rw [← List.sum_map_mul_left]
      exact List.sum_le_sum (fun v _ => by omega)
    have hLW : Len ≤ 4 + 3 * lsize vs nb fs := by
      have hrl := recs_length dF nb vs
      have : (vs.map fun v => (nb v).length + 1).sum
          = (vs.map fun v => (nb v).length).sum + vs.length := by
        rw [List.sum_map_add]; simp
      have e : Len = 4 + (vs.flatMap (rec1 dF nb)).length + 2 * fs.length := by
        rw [hLen, hI]
        simp only [input1, List.length_append, List.length_cons, List.length_nil, pairs_length]
        omega
      unfold lsize
      omega
    have hTW : vs.toFinset.card ≤ lsize vs nb fs := by
      have : vs.length ≤ (vs.map fun v => (nb v).length + 1).sum := by
        have := List.length_le_sum_of_one_le (vs.map fun v => (nb v).length + 1) (by simp)
        simpa using this
      have := List.toFinset_card_le vs
      unfold lsize
      omega
    have hws : wsum vs.toFinset (fun v => (nb v).reverse) (eadj fs) ≤ 3 * lsize vs nb fs := by
      have e : wsum vs.toFinset (fun v => (nb v).reverse) (eadj fs)
          = (∑ v ∈ vs.toFinset, ((nb v).length + 1)) +
            ∑ v ∈ vs.toFinset, (eadj fs v).length := by
        unfold wsum
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by rw [List.length_reverse]; omega)
      rw [e, List.sum_toFinset _ h.nodup]
      have := sum_eadj_le fs vs.toFinset
      unfold lsize
      omega
    have hmc : mc n ≤ 98 * (Nat.size n + 2) := by unfold mc fc; omega
    have hcore : 20 * mc n * wsum vs.toFinset (fun v => (nb v).reverse) (eadj fs)
        ≤ 5880 * ((Nat.size n + 2) * lsize vs nb fs) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hmc) hws
      refine le_trans h1 (le_of_eq ?_)
      ring
    have hX : lsize vs nb fs ≤ (Nat.size n + 2) * lsize vs nb fs :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hfsW : fs.length ≤ lsize vs nb fs := by unfold lsize; omega
    have hW0 : (vs.map fun v => (nb v).length + 1).sum ≤ lsize vs nb fs := by unfold lsize; omega
    rw [Nat.mul_assoc]
    omega
  · intro R hR
    refine ⟨(hLne R hR).1, fun v hv => ?_⟩
    exact h.lt v (List.mem_toFinset.1 ((hLne R hR).2 v hv))
  · intro i hi
    rw [oj (1 + i) (by omega) (by omega),
      show H0 + 13 * n + (1 + i) = H0 + 13 * n + 1 + i by omega]
    exact h2seg i hi

end MinDegST.Reg
end

theorem solution : type_of% @MinDegST.Reg.chk_prog1_spec := @MinDegST.Reg.chk_prog1_spec
