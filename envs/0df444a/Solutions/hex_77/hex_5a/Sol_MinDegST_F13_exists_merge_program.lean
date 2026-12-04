-- Prove2me | solution 1 for MinDegST.F13.exists_merge_program
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T18:26:09.043151+00:00
-- url     : https://prove2.me/submissions/6e817c19-9ffc-49f1-a27b-2c3aaba2bbef

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram
import Theorems.hex_09.hex_50.Thm_MinDegST_F13_parse13_spec
import Theorems.hex_90.hex_40.Thm_MinDegST_F13_outer_spec
import Theorems.hex_54.hex_85.Thm_MinDegST_F13_search_spec
import Theorems.hex_6d.hex_9e.Thm_MinDegST_F13_out13_spec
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

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

end rules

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

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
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

theorem Const.frame {n H0 k : ℕ} {σ σ' : Regs} (h : Const n H0 k σ)
    (e : ∀ a, a < 20 ∨ a = 24 → σ' a = σ a) : Const n H0 k σ' where
  r2 := by rw [e 2 (by omega)]; exact h.r2
  r3 := by rw [e 3 (by omega)]; exact h.r3
  r4 := by rw [e 4 (by omega)]; exact h.r4
  r5 := by rw [e 5 (by omega)]; exact h.r5
  r6 := by rw [e 6 (by omega)]; exact h.r6
  r7 := by rw [e 7 (by omega)]; exact h.r7
  r8 := by rw [e 8 (by omega)]; exact h.r8
  r9 := by rw [e 9 (by omega)]; exact h.r9
  r10 := by rw [e 10 (by omega)]; exact h.r10
  r11 := by rw [e 11 (by omega)]; exact h.r11
  r12 := by rw [e 12 (by omega)]; exact h.r12
  r13 := by rw [e 13 (by omega)]; exact h.r13
  r14 := by rw [e 14 (by omega)]; exact h.r14
  r15 := by rw [e 15 (by omega)]; exact h.r15
  r16 := by rw [e 16 (by omega)]; exact h.r16
  r17 := by rw [e 17 (by omega)]; exact h.r17
  r18 := by rw [e 18 (by omega)]; exact h.r18
  r19 := by rw [e 19 (by omega)]; exact h.r19
  r24 := by rw [e 24 (by omega)]; exact h.r24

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

/-! ## Pushing onto a list -/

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

/-! ## Reading edges -/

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

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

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

section
variable {V n H0 B Len : ℕ}

/-! ## Node records -/

/-! ## The forest edges -/

/-! ## All node records -/

/-! ## Parsing -/

end

/-! ## The program for one molecule -/

end MinDegST.Reg
end

section
/-! Specification of the program for the whole graph and a list of molecules. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## The input -/

section
variable {V n H0 B Len : ℕ}

/-! ## Reading the two edge lists -/

theorem eadj_length_le (es : List (ℕ × ℕ)) (v : ℕ) : (eadj es v).length ≤ 2 * es.length := by
  have := sum_eadj_le es {v}
  simpa using this

end

/-! ## The molecule loop -/

section
variable {V n H0 B Len k free N off : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
variable {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}

end

/-! ## The whole program -/

end MinDegST.Reg
end

section
/-! The edge loops do not write above the heap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

end MinDegST.Red
end

section
/-! Parsing the input of Lemma 13.2. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

variable {V n H0 B Len : ℕ}

theorem input13_length (n k : ℕ) (es fs : List (ℕ × ℕ)) :
    (input13 n k es fs).length = 4 + 2 * es.length + 2 * fs.length := by
  simp only [input13, List.length_append, List.length_cons, List.length_nil, pairs_length]
  omega

end MinDegST.F13
end

section
/-! Pure facts about the history with records: it only depends on the records of covered nodes, and
every covered node has a duplicate-free reduction tree inside its region. -/

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.Reg

variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ} {pr : ℕ → ℕ} {Q0 Q : Finset (Finset ℕ)}
variable {X Y A X' Y' A' : ℕ → ℕ}

theorem sub_step {Q : Finset (Finset ℕ)} {P R : Finset ℕ} (hR : R ∈ Q) :
    ∃ R' ∈ insert (merged Q P) (Q.filter fun R => ¬ (R ∩ P).Nonempty), R ⊆ R' := by
  by_cases h : (R ∩ P).Nonempty
  · refine ⟨_, Finset.mem_insert_self _ _, fun v hv => ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, h⟩, hv⟩)
  · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, h⟩), Finset.Subset.refl _⟩

theorem Hist.init_sub (h : Hist adj path pr Q0 X Y A Q) : ∀ R ∈ Q0, ∃ R' ∈ Q, R ⊆ R' := by
  induction h with
  | init => exact fun R hR => ⟨R, hR, Finset.Subset.refl _⟩
  | step Q x y R₁ R₂ _ _ _ _ _ _ _ _ ih =>
    intro R hR
    obtain ⟨R', hR', h1⟩ := ih R hR
    obtain ⟨R'', hR'', h2⟩ := sub_step (P := path x y) hR'
    exact ⟨R'', hR'', h1.trans h2⟩

theorem _root_.MinDegST.Red.RTree.unique {slk : ℕ → Prop} {X Y : ℕ → ℕ} {w : ℕ} {Z Z' : List ℕ}
    (h : RTree slk X Y w Z) (h' : RTree slk X Y w Z') : Z = Z' := by
  induction h generalizing Z' with
  | leaf w hs =>
    cases h' with
    | leaf => rfl
    | node _ _ _ hn => exact absurd hs hn
  | node w Zx Zy hn _ _ ihx ihy =>
    cases h' with
    | leaf _ hs => exact absurd hs hn
    | node _ Zx' Zy' _ hx hy => rw [ihx hx, ihy hy]

/-- Every covered node has a duplicate-free reduction tree inside its region, and the records
used by that tree point into the region. -/
theorem Hist.tree {T : Finset ℕ} {slk : ℕ → Prop} [DecidablePred slk]
    (hP : IsPathFun T pr path)
    (h : Hist adj path pr (MinDegST.Reg.init T slk) X Y A Q) :
    (∀ R ∈ Q, R ⊆ T) ∧ (∀ R ∈ Q, ∀ S ∈ Q, ∀ v, v ∈ R → v ∈ S → R = S) ∧
    ∀ R ∈ Q, ∀ w ∈ R, ∃ Z, RTree slk X Y w Z ∧ Z.Nodup ∧
      ∀ z ∈ Z, z ∈ R ∧ (¬ slk z → X z ∈ R ∧ Y z ∈ R ∧ A z ∈ R) := by
  induction h with
  | init =>
    have mem : ∀ R ∈ MinDegST.Reg.init T slk, ∃ a ∈ T, slk a ∧ R = {a} := by
      intro R hR
      unfold MinDegST.Reg.init at hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, rfl⟩
    refine ⟨fun R hR => ?_, fun R hR S hS v h1 h2 => ?_, fun R hR w hw => ?_⟩
    · obtain ⟨a, ha, _, rfl⟩ := mem R hR
      simpa using ha
    · obtain ⟨a, _, _, rfl⟩ := mem R hR
      obtain ⟨b, _, _, rfl⟩ := mem S hS
      rw [Finset.mem_singleton] at h1 h2
      rw [← h1, ← h2]
    · obtain ⟨a, _, hs, rfl⟩ := mem R hR
      rw [Finset.mem_singleton] at hw
      subst hw
      refine ⟨[w], .leaf w hs, List.nodup_singleton _, fun z hz => ?_⟩
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨Finset.mem_singleton_self _, fun h => absurd hs h⟩
  | step Q x y R₁ R₂ hh h1 h2 h12 hx hy hxy hrec ih =>
    obtain ⟨sub, disj, tr⟩ := ih
    have hxT := sub R₁ h1 hx
    have hyT := sub R₂ h2 hy
    have hPT := hP.sub x hxT y hyT
    have hxP := hP.left x hxT y hyT
    have hyP := hP.right x hxT y hyT
    have meet1 : (R₁ ∩ path x y).Nonempty := ⟨x, Finset.mem_inter.2 ⟨hx, hxP⟩⟩
    have meet2 : (R₂ ∩ path x y).Nonempty := ⟨y, Finset.mem_inter.2 ⟨hy, hyP⟩⟩
    have inM : ∀ R ∈ Q, (R ∩ path x y).Nonempty → R ⊆ merged Q (path x y) := by
      intro R hR hm v hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, hm⟩, hv⟩)
    have Mmem : ∀ v ∈ merged Q (path x y),
        (∃ R ∈ Q, (R ∩ path x y).Nonempty ∧ v ∈ R) ∨ v ∈ path x y := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨R, hR, hvR⟩ := Finset.mem_biUnion.1 hv
        exact Or.inl ⟨R, (Finset.mem_filter.1 hR).1, (Finset.mem_filter.1 hR).2, hvR⟩
      · exact Or.inr hv
    have apart : ∀ S ∈ Q, ¬ (S ∩ path x y).Nonempty → ∀ v ∈ S, v ∉ merged Q (path x y) := by
      intro S hS hn v hvS hvM
      rcases Mmem v hvM with ⟨R, hR, hm, hvR⟩ | hvP
      · exact hn (disj R hR S hS v hvR hvS ▸ hm)
      · exact hn ⟨v, Finset.mem_inter.2 ⟨hvS, hvP⟩⟩
    refine ⟨fun R hR => ?_, fun R hR S hS v hvR hvS => ?_, fun R hR w hw => ?_⟩
    · rcases Finset.mem_insert.1 hR with rfl | hR
      · intro v hv
        rcases Mmem v hv with ⟨R', hR', _, hvR⟩ | hvP
        · exact sub R' hR' hvR
        · exact hPT hvP
      · exact sub R (Finset.mem_filter.1 hR).1
    · rcases Finset.mem_insert.1 hR with e1 | hR <;> rcases Finset.mem_insert.1 hS with e2 | hS
      · rw [e1, e2]
      · exact absurd (e1 ▸ hvR) (apart S (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS).2 v hvS)
      · exact absurd (e2 ▸ hvS) (apart R (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2 v hvR)
      · exact disj R (Finset.mem_filter.1 hR).1 S (Finset.mem_filter.1 hS).1 v hvR hvS
    · rcases Finset.mem_insert.1 hR with rfl | hR
      swap
      · exact tr R (Finset.mem_filter.1 hR).1 w hw
      have up : ∀ R ∈ Q, (R ∩ path x y).Nonempty → ∀ z ∈ R, ∃ Z, RTree slk X Y z Z ∧ Z.Nodup ∧
          ∀ a ∈ Z, a ∈ R ∧ (¬ slk a → X a ∈ merged Q (path x y) ∧ Y a ∈ merged Q (path x y) ∧
            A a ∈ merged Q (path x y)) := by
        intro R hR hm z hz
        obtain ⟨Z, a, b, c⟩ := tr R hR z hz
        refine ⟨Z, a, b, fun q hq => ⟨(c q hq).1, fun hs => ?_⟩⟩
        obtain ⟨d, e, f⟩ := (c q hq).2 hs
        exact ⟨inM R hR hm d, inM R hR hm e, inM R hR hm f⟩
      by_cases hold : ∃ R ∈ Q, (R ∩ path x y).Nonempty ∧ w ∈ R
      · obtain ⟨R, hR, hm, hwR⟩ := hold
        obtain ⟨Z, a, b, c⟩ := up R hR hm w hwR
        exact ⟨Z, a, b, fun q hq => ⟨inM R hR hm (c q hq).1, (c q hq).2⟩⟩
      have hwP : w ∈ path x y := (Mmem w hw).resolve_left hold
      have hnew : ∀ R ∈ Q, w ∉ R := fun R hR hwR =>
        hold ⟨R, hR, ⟨w, Finset.mem_inter.2 ⟨hwR, hwP⟩⟩, hwR⟩
      obtain ⟨rX, rY, rA, _⟩ := hrec w hwP hnew
      have hns : ¬ slk w := by
        intro hs
        have : ({w} : Finset ℕ) ∈ MinDegST.Reg.init T slk := by
          unfold MinDegST.Reg.init
          exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hPT hwP, hs⟩, rfl⟩
        obtain ⟨R', hR', hsub⟩ := hh.init_sub _ this
        exact hnew R' hR' (hsub (Finset.mem_singleton_self _))
      obtain ⟨Zx, ax, bx, cx⟩ := up R₁ h1 meet1 x hx
      obtain ⟨Zy, ay, by', cy⟩ := up R₂ h2 meet2 y hy
      refine ⟨w :: (Zx ++ Zy), .node w Zx Zy hns (rX ▸ ax) (rY ▸ ay), ?_, fun q hq => ?_⟩
      · rw [List.nodup_cons, List.nodup_append]
        refine ⟨fun h => ?_, bx, by', fun a ha b hb e => ?_⟩
        · rcases List.mem_append.1 h with h | h
          · exact hnew R₁ h1 (cx w h).1
          · exact hnew R₂ h2 (cy w h).1
        · exact h12 (disj R₁ h1 R₂ h2 a (cx a ha).1 (e ▸ (cy b hb).1))
      · rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨hw, fun _ => ⟨?_, ?_, Finset.mem_union_right _ rA⟩⟩
          · rw [rX]; exact inM R₁ h1 meet1 hx
          · rw [rY]; exact inM R₂ h2 meet2 hy
        · rcases List.mem_append.1 hq with hq | hq
          · exact ⟨inM R₁ h1 meet1 (cx q hq).1, (cx q hq).2⟩
          · exact ⟨inM R₂ h2 meet2 (cy q hq).1, (cy q hq).2⟩

end MinDegST.Red
end

section
/-! The merge along an edge, recording for each newly covered node the edge and a neighbour of the
node on the path. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Red
end

section
/-! The scan of the queue of covered nodes with the recording merge. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

end

end MinDegST.Red
end

section
/-! Changing the root of a rooted tree, and the path function and history under it. -/

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

/-- `v` and `w` are joined by a parent link. -/
def Link (pr : ℕ → ℕ) (v w : ℕ) : Prop := pr w = v + 1 ∨ pr v = w + 1

instance (pr : ℕ → ℕ) (v w : ℕ) : Decidable (Link pr v w) := by unfold Link; infer_instance

end MinDegST.F13
end

section
/-! The loop running the region procedure with records on every component of the forest. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

section
variable {V n k H0 W : ℕ} {es fs : List (ℕ × ℕ)} {Cmp : ℕ → Finset ℕ} {root pr dep : ℕ → ℕ}
variable {path : ℕ → ℕ → Finset ℕ}

end

end MinDegST.F13
end

section
/-! The search for a graph edge joining two components with both ends covered. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

end MinDegST.F13
end

section
/-! Parsing the input of Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

end MinDegST.Red
end

section
/-! The reduction work list and the output of the kept forest edges. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

section
variable {n H0 V W k u : ℕ} {X Y A dF : ℕ → ℕ}

end

/-! ## The kept forest edges -/

/-! ## The length cell -/

end MinDegST.Red
end

section
/-! Reducing both ends of the chosen edge and writing the new forest. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

variable {n H0 V W k u : ℕ} {X Y A dF : ℕ → ℕ}

end MinDegST.F13
end

section
/-! Lemma 13.2: the program specification. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

/-- The program for Lemma 13.2: run the region procedure with records on every component of the
forest, find the first graph edge between two components with both ends in regions, reduce both
ends and output the swapped forest together with that edge. -/
theorem chk_exists_merge_program : ∃ prog13 : Stmt, ∀ (V n k : ℕ) (es fs : List (ℕ × ℕ))
    (Cmp : ℕ → Finset ℕ) (root pr dep : ℕ → ℕ) (path : ℕ → ℕ → Finset ℕ),
    Data n k es fs Cmp root pr dep path → ∀ (I : List ℕ), I = input13 n k es fs →
    ∀ (σ : Regs), σ 0 = (I.length : ℤ) → Seg σ 1 I → (∀ a, I.length < a → σ a = 0) →
    Bounded V σ → 200 * (n + I.length) + 2000 ≤ V →
    Runs V prog13 σ (fun t σ' =>
      t ≤ 1000000 * (Nat.size n + 2) * (n + es.length + fs.length + 1) ∧
      ∃ (X Y A : ℕ → ℕ) (Q : ℕ → Finset (Finset ℕ)),
        (∀ v < n, Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) X Y A (Q (root v)) ∧
          Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (Q (root v))) ∧
        ∃ e ∈ es, e.2 ∉ Cmp e.1 ∧ (∃ R ∈ Q (root e.1), e.1 ∈ R) ∧
          (∃ R ∈ Q (root e.2), e.2 ∈ R) ∧
          ∀ Z1 Z2, RTree (slk k fs) X Y e.1 Z1 → RTree (slk k fs) X Y e.2 Z2 → Z1.Nodup →
            Z2.Nodup → ∃ D1 D2 : List ℕ, D1.Perm Z1 ∧ D2.Perm Z2 ∧
              ∀ out, out = pairs (adds (slk k fs) X Y D1 ++ adds (slk k fs) X Y D2 ++
                  kept (mark (slk k fs) A (D1 ++ D2)) fs ++ [e]) →
                σ' 0 = (out.length : ℤ) ∧ Seg σ' 1 out) := by
  refine ⟨prog13, ?_⟩
  intro V n k es fs Cmp root pr dep path D I hI σ h0 hseg hzero hb hV
  obtain ⟨Len, hLen⟩ : ∃ Len, Len = I.length := ⟨_, rfl⟩
  have hIlen : Len = 4 + 2 * es.length + 2 * fs.length := by
    rw [hLen, hI, input13_length]
  have hkn := D.k_lt
  have hn : σ 1 = (n : ℤ) := by
    have := hseg 0 (by omega)
    simpa [hI, input13] using this
  have hm : σ 2 = (es.length : ℤ) := by
    have := hseg 1 (by omega)
    simpa [hI, input13] using this
  unfold prog13
  refine r_seq (relocate_spec σ Len es.length (by omega) (hLen ▸ h0) hm hb (by omega) _ ?_)
  intro t1 σ1 B ht1 hBdef c0 c1 ccopy czero hb1
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = B + Len + 32 := ⟨_, rfl⟩
  have hB : 256 ≤ B := by omega
  have hH : 256 ≤ H0 := by omega
  obtain ⟨W, hW⟩ : ∃ W, W = H0 + 15 * n + 8 + 4 * es.length + 4 * fs.length := ⟨_, rfl⟩
  have hWlo : H0 + 15 * n + 8 ≤ W := by omega
  have hWV : W + 8 * n + 2 * fs.length + 100 ≤ V := by omega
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
  have main : Runs V main13 σ1 (fun t σ' =>
      t ≤ (∑ v ∈ Finset.range n, wt n es fs v) + 42 * n + 64 * es.length + 64 * fs.length + 200 ∧
      ∃ (O : ℕ) (out : List ℕ), σ' 1 = (O : ℤ) ∧ σ' O = (out.length : ℤ) ∧ Seg σ' (O + 1) out ∧
        64 ≤ O ∧ out.length + 32 < O ∧ O + out.length + 40 ≤ V ∧
        out.length ≤ 2 * n + 2 * fs.length + 2 ∧
      ∃ (X Y A : ℕ → ℕ) (Q : ℕ → Finset (Finset ℕ)),
        (∀ v < n, Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) X Y A (Q (root v)) ∧
          Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (Q (root v))) ∧
        ∃ e ∈ es, e.2 ∉ Cmp e.1 ∧ (∃ R ∈ Q (root e.1), e.1 ∈ R) ∧
          (∃ R ∈ Q (root e.2), e.2 ∈ R) ∧
          ∀ Z1 Z2, RTree (slk k fs) X Y e.1 Z1 → RTree (slk k fs) X Y e.2 Z2 → Z1.Nodup →
            Z2.Nodup → ∃ D1 D2 : List ℕ, D1.Perm Z1 ∧ D2.Perm Z2 ∧
              ∀ out', out' = pairs (adds (slk k fs) X Y D1 ++ adds (slk k fs) X Y D2 ++
                  kept (mark (slk k fs) A (D1 ++ D2)) fs ++ [e]) → out' = out) := by
    unfold main13
    refine r_seq (r_mono (setup_spec (n := n) c0 c1 e1n (by omega) (by omega) hH0) ?_)
    rintro t2 σ2 ⟨ht2, hcn, h21, _, _, h2_1, k2⟩
    have mem2 : ∀ a, 26 ≤ a → σ2 a = σ1 a := k2
    have hC := hcn 0 (update σ2 24 0) (by rw [update_self]; simp)
      (fun a ha => update_of_ne (by omega) ..)
    have creg : ∀ a, a < 20 → (update σ2 24 0) a = σ2 a :=
      fun a ha => update_of_ne (by omega) ..
    have lay2 : Lay V n H0 B Len I σ2 := by
      refine ⟨by omega, hH0, hbound, hLen.symm,
        hseg1.congr (fun b h1 h2 => mem2 b (by omega)), ?_, ?_, ?_, ?_⟩
      · rw [← creg 3 (by omega)]; exact hC.r3
      · rw [← creg 5 (by omega)]; exact hC.r5
      · rw [← creg 6 (by omega)]; exact hC.r6
      · rw [← creg 7 (by omega)]; exact hC.r7
    have heap2 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ2 := by
      refine ⟨h21, le_rfl, fun v hv => ?_, fun v hv => ?_⟩
      · show σ2 (H0 + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
      · show σ2 (H0 + n + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
    have hd0 : ∀ v < n, σ2 (H0 + 2 * n + v) = 0 := fun v _ => by
      rw [mem2 _ (by omega)]; exact hz _ (by omega)
    refine r_seq (r_mono (parse13_spec (n := n) (k := k) (es := es) (fs := fs) (hI ▸ lay2) h2_1
      D.es_lt D.fs_lt heap2 hd0 hB) ?_)
    rintro t3 σ3 ⟨ht3, k3, hd3, heap3, h324, h3112, h3133, h3132, h3111, hhi3⟩
    rw [← hW] at heap3 hhi3
    have kreg : ∀ a, a < 20 → σ3 a = σ2 a := fun a ha =>
      k3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    have cn3 : Const n H0 k σ3 := hcn k σ3 h324 kreg
    have h2r : σ3 2 = (n : ℤ) := cn3.r2
    have h3r := cn3.r3
    have h21' := heap3.r21
    unfold alloc
    refine r_seq ?_
    refine r_seq (r_copy ?_)
    rw [h21']
    refine r_seq (r_addN W n (update_self ..) (by simp (disch := omega) only [update_of_ne, h2r])
      (by omega) ?_)
    refine r_seq (r_addN (W + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_addN (W + n + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_addN (W + n + n + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_addN (W + n + n + n + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_const (by simp) ?_)
    refine r_const (by simp; omega) ?_
    obtain ⟨σ4, hσ4⟩ : ∃ σ4 : Regs, σ4 = update (update (update (update (update (update (update
        (update σ3 100 (W : ℤ)) 101 ((W + n : ℕ) : ℤ)) 102 ((W + n + n : ℕ) : ℤ)) 104
        ((W + n + n + n : ℕ) : ℤ)) 105 ((W + n + n + n + n : ℕ) : ℤ)) 106
        ((W + n + n + n + n + n : ℕ) : ℤ)) 26 0) 20 1 := ⟨_, rfl⟩
    rw [← hσ4]
    have k4 : ∀ a, a ≠ 20 → a ≠ 26 → (a < 100 ∨ 107 ≤ a) → σ4 a = σ3 a := by
      intro a a1 a2 a3
      have b : a ≠ 100 ∧ a ≠ 101 ∧ a ≠ 102 ∧ a ≠ 104 ∧ a ≠ 105 ∧ a ≠ 106 := by
        omega
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
      rw [hσ4]
      simp only [update_of_ne a1, update_of_ne a2, update_of_ne b1, update_of_ne b2,
        update_of_ne b3, update_of_ne b4, update_of_ne b5, update_of_ne b6]
    have r100 : σ4 100 = (W : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]
    have r101 : σ4 101 = ((W + n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]
    have r102 : σ4 102 = ((W + 2 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have r104 : σ4 104 = ((W + 3 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have r105 : σ4 105 = ((W + 4 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have r106 : σ4 106 = ((W + 5 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have cn4 : Const n H0 k σ4 :=
      cn3.frame (fun a ha => k4 a (by omega) (by omega) (by omega))
    have G4 : Glob n k H0 W es fs σ4 := by
      have heap4 : Heap n H0 W (eadj es) (eadj fs) σ4 := by
        refine heap3.frame (k4 21 (by omega) (by omega) (by omega)) (fun a ha => ?_)
        exact k4 a (by omega) (by omega) (by omega)
      refine ⟨cn4, heap4.g, heap4.f, fun v hv => ?_, r100, r101, r102⟩
      rw [k4 _ (by omega) (by omega) (by omega)]
      exact hd3 v hv
    have hfsV : 2 * fs.length ≤ V := by omega
    have SZ : Sizes V n H0 W es fs :=
      ⟨hH, hWlo, by omega, by omega, hfsV, by omega⟩
    -- cells above the heads are still zero
    have zero4 : ∀ a, H0 + 3 * n ≤ a → a < H0 + 15 * n + 8 → σ4 a = 0 := by
      intro a a1 a2
      rw [k4 a (by omega) (by omega) (by omega),
        k3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) a2, mem2 a (by omega)]
      exact hz a (by omega)
    have zeroW : ∀ a, W ≤ a → σ4 a = 0 := by
      intro a a1
      rw [k4 a (by omega) (by omega) (by omega), hhi3 a a1, mem2 a (by omega)]
      exact hz a (by omega)
    refine r_seq (r_mono (outer_spec D SZ G4 (by omega)
      (fun v hv => ⟨zero4 _ (by omega) (by omega), zero4 _ (by omega) (by omega)⟩)
      (fun a a1 _ => zeroW a a1)) ?_)
    rintro t5 σ5 ⟨ht5, k5, j, st, QC, Iv, hall⟩
    have G5 := Iv.glob
    have QCroot : ∀ v < n, QC (root v) = QC v := by
      intro v hv
      exact (Iv.res v hv (hall v hv)).2.2.1 _ (D.tree v hv).root_mem
    have hout5 : ∀ v < n,
        Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (QC (root v)) := by
      intro v hv
      rw [QCroot v hv]
      exact (Iv.res v hv (hall v hv)).1
    have hcov : ∀ v < n, (0 < σ5 (H0 + 6 * n + v) ↔ ∃ R ∈ QC v, v ∈ R) := by
      intro v hv
      obtain ⟨_, _, _, a, b⟩ := Iv.res v hv (hall v hv)
      rw [← b]
      omega
    have hdiff : ∀ a < n, ∀ b < n, (st a ≠ st b ↔ b ∉ Cmp a) := by
      intro a ha b hb
      rw [← Iv.closed a ha (hall a ha) b hb]
      exact ⟨fun h c => h c.symm, fun h c => h c.symm⟩
    -- the search
    have hex : ∃ e ∈ es, GoodE st (fun v => σ5 (H0 + 6 * n + v)) e := by
      obtain ⟨e, he, h1, h2, h3⟩ := D.good QC hout5
      obtain ⟨a, b⟩ := D.es_lt e he
      rw [QCroot _ a] at h2
      rw [QCroot _ b] at h3
      exact ⟨e, he, (hdiff _ a _ b).2 h1, (hcov _ a).2 h2, (hcov _ b).2 h3⟩
    have in5 : ∀ c, B ≤ c → c < H0 → σ5 c = σ1 c := by
      intro c c1' c2
      rw [k5 c (by omega) (by omega) (by omega), k4 c (by omega) (by omega) (by omega),
        k3 c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), mem2 c (by omega)]
    have hpes : Seg σ1 (B + 3) (pairs es) := by
      intro i hi
      rw [pairs_length] at hi
      have h := hseg1 (2 + i) (by omega)
      rw [show B + 3 + i = B + 1 + (2 + i) by omega, h]
      congr 1
      have e : I[2 + i]? = (pairs es)[i]? := by
        rw [hI]
        unfold input13
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by simp), List.getElem?_append_left
          (by rw [pairs_length]; simpa using hi)]
        simp
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem
        (by rw [pairs_length]; omega)] at e
      exact Option.some.inj e
    have hpfs : Seg σ1 (B + 5 + 2 * es.length) (pairs fs) := by
      intro i hi
      rw [pairs_length] at hi
      have h := hseg1 (4 + 2 * es.length + i) (by omega)
      rw [show B + 5 + 2 * es.length + i = B + 1 + (4 + 2 * es.length + i) by omega, h]
      congr 1
      have hl : ([n, es.length] ++ pairs es ++ [k, fs.length]).length = 4 + 2 * es.length := by
        simp only [List.length_append, List.length_cons, List.length_nil, pairs_length]
        omega
      have e : I[4 + 2 * es.length + i]? = (pairs fs)[i]? := by
        rw [hI]
        unfold input13
        rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem
        (by rw [pairs_length]; omega)] at e
      exact Option.some.inj e
    have k5r : ∀ c, (c < 20 ∨ c = 24 ∨ c = 104 ∨ c = 105 ∨ c = 106 ∨ c = 111 ∨ c = 112 ∨
        c = 132 ∨ c = 133) → σ5 c = σ4 c := fun c hc =>
      k5 c (by omega) (by omega) (by omega)
    have h5132 : σ5 132 = ((B + 3 : ℕ) : ℤ) := by
      rw [k5r 132 (by omega), k4 132 (by omega) (by omega) (by omega)]; exact h3132
    have h5133 : σ5 133 = (es.length : ℤ) := by
      rw [k5r 133 (by omega), k4 133 (by omega) (by omega) (by omega)]; exact h3133
    have SP : SPre n V H0 (B + 3) es st (fun v => σ5 (H0 + 6 * n + v)) σ5 := by
      refine ⟨G5.cn.r3, G5.cn.r8, G5.cn.r11, G5.cn.r19, by omega, by omega, by omega,
        hpes.congr (fun c c1' c2 => ?_), Iv.stm, fun _ _ => rfl, D.es_lt⟩
      rw [pairs_length] at c2
      exact in5 c (by omega) (by omega)
    refine r_seq (r_mono (search_spec SP h5132 h5133 hex) ?_)
    rintro t6 σ6 ⟨ht6, k6, e, he, hgood, h6150, h6151⟩
    obtain ⟨han, hbn⟩ := D.es_lt e he
    have h1 : e.2 ∉ Cmp e.1 := (hdiff _ han _ hbn).1 hgood.1
    obtain ⟨R1, hR1, hu1⟩ := (hcov _ han).1 hgood.2.1
    obtain ⟨R2, hR2, hu2⟩ := (hcov _ hbn).1 hgood.2.2
    obtain ⟨X, hX⟩ : ∃ X, X = rd σ5 W := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = rd σ5 (W + n) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = rd σ5 (W + 2 * n) := ⟨_, rfl⟩
    have hHist : ∀ v < n,
        Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) X Y A (QC v) := by
      intro v hv
      rw [hX, hY, hA]
      exact (Iv.res v hv (hall v hv)).2.1
    have tree : ∀ v < n, ∀ R ∈ QC v, v ∈ R → ∃ Z, RTree (slk k fs) X Y v Z ∧ Z.Nodup ∧
        (∀ z ∈ Z, z ∈ Cmp v) ∧ ∀ z ∈ Z, ¬ slk k fs z → X z < n ∧ Y z < n ∧ A z < n := by
      intro v hv R hR hvR
      obtain ⟨sub, _, htree⟩ := (hHist v hv).tree (D.pfun v hv)
      obtain ⟨Z, a, b, c⟩ := htree R hR v hvR
      refine ⟨Z, a, b, fun z hz => sub R hR (c z hz).1, fun z hz hs => ?_⟩
      obtain ⟨x, y, w⟩ := (c z hz).2 hs
      exact ⟨D.cmp_lt v hv _ (sub R hR x), D.cmp_lt v hv _ (sub R hR y),
        D.cmp_lt v hv _ (sub R hR w)⟩
    obtain ⟨Z1, t1', n1, m1, r1⟩ := tree _ han R1 hR1 hu1
    obtain ⟨Z2, t2', n2, m2, r2⟩ := tree _ hbn R2 hR2 hu2
    have hdisj : (Z1 ++ Z2).Nodup := by
      rw [List.nodup_append]
      refine ⟨n1, n2, fun a ha b hb c => h1 ?_⟩
      have x := (D.cmp_eq _ han a (m1 a ha)).1
      have y := (D.cmp_eq _ hbn b (m2 b hb)).1
      rw [← c, x] at y
      exact y ▸ D.self _ hbn
    have hZn : ∀ z ∈ Z1 ++ Z2, z < n := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact D.cmp_lt _ han z (m1 z hz)
      · exact D.cmp_lt _ hbn z (m2 z hz)
    have hrec : ∀ z ∈ Z1 ++ Z2, ¬ (eadj fs z).length ≤ k → σ6 (W + z) = (X z : ℤ) ∧
        σ6 (W + n + z) = (Y z : ℤ) ∧ σ6 (W + 2 * n + z) = (A z : ℤ) ∧ X z < n ∧ Y z < n ∧
        A z < n := by
      intro z hz hs
      have hzn := hZn z hz
      have cast : ∀ a, W ≤ a → a < W + 3 * n → σ6 a = (((σ5 a).toNat : ℕ) : ℤ) := by
        intro a a1 a2
        rw [k6 a (by omega)]
        exact (Int.toNat_of_nonneg (Iv.nn a a1 a2)).symm
      have lt : X z < n ∧ Y z < n ∧ A z < n := by
        rcases List.mem_append.1 hz with hz | hz
        · exact r1 z hz hs
        · exact r2 z hz hs
      refine ⟨?_, ?_, ?_, lt⟩
      · rw [hX]; exact cast _ (by omega) (by omega)
      · rw [hY]; exact cast _ (by omega) (by omega)
      · rw [hA]; exact cast _ (by omega) (by omega)
    have c6 : ∀ c, (c < 136 ∨ 152 ≤ c) → (c < 20 ∨ c = 24 ∨ c = 104 ∨ c = 105 ∨ c = 106 ∨
        c = 111 ∨ c = 112) → σ6 c = σ4 c := fun c a b => by
      rw [k6 c a, k5r c (by omega)]
    have OP : OPre n H0 V W k (B + 5 + 2 * es.length) e.1 e.2 X Y A fs σ6 := by
      refine
        { base := hH, lo := hWlo, hi := hWV, deg := hfsV, m_le := D.fs_le, lt := D.fs_lt,
          a_lt := han, b_lt := hbn, pbase := by omega, ptop := by omega,
          r3 := by rw [k6 3 (by omega)]; exact G5.cn.r3
          r7 := by rw [k6 7 (by omega)]; exact G5.cn.r7
          r24 := by rw [k6 24 (by omega)]; exact G5.cn.r24
          r100 := by rw [k6 100 (by omega)]; exact G5.r100
          r101 := by rw [k6 101 (by omega)]; exact G5.r101
          r102 := by rw [k6 102 (by omega)]; exact G5.r102
          r104 := by rw [c6 104 (by omega) (by omega)]; exact r104
          r105 := by rw [c6 105 (by omega) (by omega)]; exact r105
          r106 := by rw [c6 106 (by omega) (by omega)]; exact r106
          r111 := by
            rw [c6 111 (by omega) (by omega), k4 111 (by omega) (by omega) (by omega)]
            exact h3111
          r112 := by
            rw [c6 112 (by omega) (by omega), k4 112 (by omega) (by omega) (by omega)]
            exact h3112
          r150 := h6150, r151 := h6151
          inp := hpfs.congr (fun c c1' c2 => by
            rw [pairs_length] at c2
            rw [k6 c (by omega)]
            exact in5 c (by omega) (by omega))
          d := fun v hv => by rw [k6 _ (by omega)]; exact G5.d v hv
          del := fun v hv => by
            rw [k6 _ (by omega), k5 _ (by omega) (by omega) (by omega)]
            exact zeroW _ (by omega) }
    have hdeg : ∀ z, (eadj fs z).length ≤ V := fun z => le_trans (eadj_length_le fs z) hfsV
    refine r_mono (out13_spec OP t1' t2' hdisj hZn hrec hdeg) ?_
    rintro t7 σ7 ⟨ht7, D1, D2, p1, p2, hres⟩
    obtain ⟨out, ho⟩ : ∃ out, out = pairs (adds (fun v => (eadj fs v).length ≤ k) X Y D1 ++
        adds (fun v => (eadj fs v).length ≤ k) X Y D2 ++
        kept (mark (fun v => (eadj fs v).length ≤ k) A (D1 ++ D2)) fs ++ [(e.1, e.2)]) :=
      ⟨_, rfl⟩
    obtain ⟨o1, o2, o3, o4⟩ := hres out ho
    have hlenZ : Z1.length + Z2.length ≤ n := by
      rw [← List.length_append, ← List.toFinset_card_of_nodup hdisj]
      have : (Z1 ++ Z2).toFinset ⊆ Finset.range n := fun v hv =>
        Finset.mem_range.2 (hZn v (List.mem_toFinset.1 hv))
      simpa using Finset.card_le_card this
    refine ⟨by omega, W + 5 * n, out, o1, o2, o3, by omega, by omega, by omega, o4,
      X, Y, A, QC, fun v hv => ⟨by rw [QCroot v hv]; exact hHist v hv, hout5 v hv⟩,
      e, he, h1, ?_, ?_, fun Z1' Z2' hZ1' hZ2' _ _ => ?_⟩
    · rw [QCroot _ han]; exact ⟨R1, hR1, hu1⟩
    · rw [QCroot _ hbn]; exact ⟨R2, hR2, hu2⟩
    · have x : Z1' = Z1 := hZ1'.unique t1'
      have y : Z2' = Z2 := hZ2'.unique t2'
      refine ⟨D1, D2, x ▸ p1, y ▸ p2, fun out' ho' => ?_⟩
      rw [ho', ho]
      have ea : ∀ l, adds (slk k fs) X Y l = adds (fun v => (eadj fs v).length ≤ k) X Y l := by
        intro l
        unfold adds
        congr 1
      have em : mark (slk k fs) A (D1 ++ D2)
          = mark (fun v => (eadj fs v).length ≤ k) A (D1 ++ D2) := by
        funext v
        unfold mark
        exact if_congr Iff.rfl rfl rfl
      rw [ea, ea, em]
  refine r_seq (r_mono (r_bounded hb1 main) ?_)
  rintro t2 σ2 ⟨⟨ht2, O, out, o1, o2, o3, o4, o5, o6, o7, X, Y, A, Q, hQ, e, he, h1, h2, h3, h4⟩,
    hb2⟩
  refine writeOut_spec σ2 O out.length o1 o2 o4 o5 hb2 o6 _ ?_
  intro t3 σ3 ht3 w0 wj
  refine ⟨?_, X, Y, A, Q, hQ, e, he, h1, h2, h3, fun Z1 Z2 a b c d => ?_⟩
  · have s1 : (∑ v ∈ Finset.range n, wt n es fs v) =
        25 * (∑ v ∈ Finset.range n, (eadj fs v).length) +
        (∑ v ∈ Finset.range n, (eadj es v).length) * (mc n + 30) + n * (2 * mc n + 120) := by
      have e : (∑ v ∈ Finset.range n, wt n es fs v) =
          (∑ v ∈ Finset.range n, 25 * (eadj fs v).length) +
          (∑ v ∈ Finset.range n, (eadj es v).length * (mc n + 30)) +
          ∑ _v ∈ Finset.range n, (2 * mc n + 120) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        unfold wt pw
        omega
      rw [e, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
    have s2 := sum_eadj_le fs (Finset.range n)
    have s3 := sum_eadj_le es (Finset.range n)
    have hmc : mc n ≤ 98 * (Nat.size n + 2) := by unfold mc fc; omega
    obtain ⟨M, hM⟩ : ∃ M, M = Nat.size n + 2 := ⟨_, rfl⟩
    rw [← hM] at hmc ⊢
    have m1 : (∑ v ∈ Finset.range n, (eadj es v).length) * (mc n + 30)
        ≤ 226 * (M * es.length) := by
      refine le_trans (Nat.mul_le_mul s3 (show mc n + 30 ≤ 113 * M by omega)) (le_of_eq ?_)
      ring
    have m2 : n * (2 * mc n + 120) ≤ 256 * (M * n) := by
      refine le_trans (Nat.mul_le_mul_left n (show 2 * mc n + 120 ≤ 256 * M by omega))
        (le_of_eq ?_)
      ring
    have M2 : 2 ≤ M := by omega
    have a1 : n ≤ M * n := Nat.le_mul_of_pos_left n (by omega)
    have a2 : es.length ≤ M * es.length := Nat.le_mul_of_pos_left _ (by omega)
    have a3 : fs.length ≤ M * fs.length := Nat.le_mul_of_pos_left _ (by omega)
    have eK : 1000000 * M * (n + es.length + fs.length + 1)
        = 1000000 * (M * n) + 1000000 * (M * es.length) + 1000000 * (M * fs.length)
          + 1000000 * M := by ring
    rw [eK]
    omega
  · obtain ⟨D1, D2, p1, p2, hfin⟩ := h4 Z1 Z2 a b c d
    refine ⟨D1, D2, p1, p2, fun out' ho' => ?_⟩
    rw [hfin out' ho']
    refine ⟨w0, fun i hi => ?_⟩
    rw [wj (1 + i) (by omega) (by omega), show O + (1 + i) = O + 1 + i by omega]
    exact o3 i hi

end MinDegST.F13
end

theorem solution : type_of% @MinDegST.F13.chk_exists_merge_program := @MinDegST.F13.chk_exists_merge_program
