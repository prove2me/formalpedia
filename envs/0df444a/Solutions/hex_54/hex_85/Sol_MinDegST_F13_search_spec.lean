-- Prove2me | solution 1 for MinDegST.F13.search_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T18:10:27.707338+00:00
-- url     : https://prove2.me/submissions/da26f159-21c9-4bb2-9983-6f0df7cc2ab5

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram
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

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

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

/-! ## Reading edges -/

/-! ## Set-up and output -/

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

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
/-! The search for a graph edge joining two components with both ends covered. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem test_spec {n V H0 P : ℕ} {es : List (ℕ × ℕ)} {st : ℕ → ℕ} {u : ℕ → ℤ} {σ τ : Regs}
    (S : SPre n V H0 P es st u σ) (k : SKeep σ τ) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h140 : τ 140 = (a : ℤ)) (h141 : τ 141 = (b : ℤ)) :
    Runs V test τ (fun t τ' => t ≤ 22 ∧
      (∀ c, (c < 142 ∨ 152 ≤ c ∨ c = 146 ∨ c = 147 ∨ c = 148 ∨ c = 149) → c ≠ 138 → τ' c = τ c) ∧
      ((GoodE st u (a, b) ∧ τ' 138 = 1 ∧ τ' 150 = (a : ℤ) ∧ τ' 151 = (b : ℤ)) ∨
        (¬ GoodE st u (a, b) ∧ τ' 138 = τ 138 ∧ τ' 150 = τ 150 ∧ τ' 151 = τ 151))) := by
  have hbase := S.base
  have htop := S.top
  have hbd := S.bound
  have h3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [k 3 (by omega)]; exact S.r3
  have h8 : τ 8 = ((H0 + 3 * n : ℕ) : ℤ) := by rw [k 8 (by omega)]; exact S.r8
  have h11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [k 11 (by omega)]; exact S.r11
  have h19 : τ 19 = ((0 : ℕ) : ℤ) := by rw [k 19 (by omega)]; exact S.r19
  have sa : τ (H0 + 3 * n + a) = (st a : ℤ) := by rw [k _ (by omega)]; exact S.stm a ha
  have sb : τ (H0 + 3 * n + b) = (st b : ℤ) := by rw [k _ (by omega)]; exact S.stm b hb
  have ua : τ (H0 + 6 * n + a) = u a := by rw [k _ (by omega)]; exact S.um a ha
  have ub : τ (H0 + 6 * n + b) = u b := by rw [k _ (by omega)]; exact S.um b hb
  unfold test
  refine r_seq (r_addN (H0 + 3 * n) a h8 h140 (by omega) ?_)
  refine r_seq (r_loadN (H0 + 3 * n + a) (st a : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, sa]) ?_)
  refine r_seq (r_addN (H0 + 3 * n) b (by simp (disch := omega) only [update_of_ne, h8])
    (by simp (disch := omega) only [update_of_ne, h141]) (by omega) ?_)
  refine r_seq (r_loadN (H0 + 3 * n + b) (st b : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, sb]) ?_)
  obtain ⟨τ1, hτ1⟩ : ∃ τ1 : Regs, τ1 = update (update (update (update τ 142
      ((H0 + 3 * n + a : ℕ) : ℤ)) 142 (st a : ℤ)) 143 ((H0 + 3 * n + b : ℕ) : ℤ)) 143 (st b : ℤ) :=
    ⟨_, rfl⟩
  rw [← hτ1]
  have k1 : ∀ c, c ≠ 142 → c ≠ 143 → τ1 c = τ c := by
    intro c c1 c2
    rw [hτ1]
    simp only [update_of_ne c1, update_of_ne c2]
  have q142 : τ1 142 = (st a : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q143 : τ1 143 = (st b : ℤ) := by rw [hτ1, update_self]
  have hboth : st a ≠ st b → Runs V both τ1 (fun t τ' => t ≤ 14 ∧
      (∀ c, (c < 142 ∨ 152 ≤ c ∨ c = 146 ∨ c = 147 ∨ c = 148 ∨ c = 149) → c ≠ 138 → τ' c = τ c) ∧
      ((GoodE st u (a, b) ∧ τ' 138 = 1 ∧ τ' 150 = (a : ℤ) ∧ τ' 151 = (b : ℤ)) ∨
        (¬ GoodE st u (a, b) ∧ τ' 138 = τ 138 ∧ τ' 150 = τ 150 ∧ τ' 151 = τ 151))) := by
    intro hne
    unfold both
    refine r_seq (r_addN (H0 + 6 * n) a (by rw [k1 11 (by omega) (by omega)]; exact h11)
      (by rw [k1 140 (by omega) (by omega)]; exact h140) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 6 * n + a) (u a) (update_self ..)
      (by rw [update_of_ne (by omega), k1 _ (by omega) (by omega)]; exact ua) ?_)
    obtain ⟨τ2, hτ2⟩ : ∃ τ2 : Regs, τ2 = update (update τ1 144 ((H0 + 6 * n + a : ℕ) : ℤ)) 144
        (u a) := ⟨_, rfl⟩
    rw [← hτ2]
    have k2 : ∀ c, c ≠ 142 → c ≠ 143 → c ≠ 144 → τ2 c = τ c := by
      intro c c1 c2 c3
      rw [hτ2, update_of_ne c3, update_of_ne c3, k1 c c1 c2]
    have q144 : τ2 144 = u a := by rw [hτ2, update_self]
    have q19 : τ2 19 = ((0 : ℕ) : ℤ) := by
      rw [k2 19 (by omega) (by omega) (by omega)]; exact h19
    refine r_ifle (fun c1 => ?_) (fun c1 => ?_)
    · rw [q144, q19] at c1
      refine r_skip ⟨by omega, fun c hc _ => k2 c (by omega) (by omega) (by omega),
        Or.inr ⟨fun g => ?_, k2 138 (by omega) (by omega) (by omega),
          k2 150 (by omega) (by omega) (by omega), k2 151 (by omega) (by omega) (by omega)⟩⟩
      have : 0 < u a := g.2.1
      omega
    · rw [q144, q19] at c1
      refine r_seq (r_addN (H0 + 6 * n) b
        (by rw [k2 11 (by omega) (by omega) (by omega)]; exact h11)
        (by rw [k2 141 (by omega) (by omega) (by omega)]; exact h141) (by omega) ?_)
      refine r_seq (r_loadN (H0 + 6 * n + b) (u b) (update_self ..)
        (by rw [update_of_ne (by omega), k2 _ (by omega) (by omega) (by omega)]; exact ub) ?_)
      obtain ⟨τ3, hτ3⟩ : ∃ τ3 : Regs, τ3 = update (update τ2 145 ((H0 + 6 * n + b : ℕ) : ℤ)) 145
          (u b) := ⟨_, rfl⟩
      rw [← hτ3]
      have k3 : ∀ c, c ≠ 142 → c ≠ 143 → c ≠ 144 → c ≠ 145 → τ3 c = τ c := by
        intro c c1 c2 c3 c4
        rw [hτ3, update_of_ne c4, update_of_ne c4, k2 c c1 c2 c3]
      have q145 : τ3 145 = u b := by rw [hτ3, update_self]
      have r19 : τ3 19 = ((0 : ℕ) : ℤ) := by
        rw [k3 19 (by omega) (by omega) (by omega) (by omega)]; exact h19
      refine r_ifle (fun c2 => ?_) (fun c2 => ?_)
      · rw [q145, r19] at c2
        refine r_skip ⟨by omega, fun c hc _ => k3 c (by omega) (by omega) (by omega) (by omega),
          Or.inr ⟨fun g => ?_, k3 138 (by omega) (by omega) (by omega) (by omega),
            k3 150 (by omega) (by omega) (by omega) (by omega),
            k3 151 (by omega) (by omega) (by omega) (by omega)⟩⟩
        have : 0 < u b := g.2.2
        omega
      · rw [q145, r19] at c2
        unfold choose
        refine r_seq (r_copy ?_)
        refine r_seq (r_copy ?_)
        refine r_const (by simp; omega) ?_
        refine ⟨by omega, fun c hc hc' => ?_, Or.inl ⟨⟨hne, show 0 < u a by omega, show 0 < u b by omega⟩, ?_, ?_, ?_⟩⟩
        · rw [update_of_ne hc', update_of_ne (by omega), update_of_ne (by omega)]
          exact k3 c (by omega) (by omega) (by omega) (by omega)
        · rw [update_self]
        · rw [update_of_ne (by omega), update_of_ne (by omega), update_self,
            k3 140 (by omega) (by omega) (by omega) (by omega)]
          exact h140
        · rw [update_of_ne (by omega), update_self, update_of_ne (by omega),
            k3 141 (by omega) (by omega) (by omega) (by omega)]
          exact h141
  refine r_ifle (fun c1 => ?_) (fun c1 => ?_)
  · refine r_ifle (fun c2 => ?_) (fun c2 => ?_)
    · rw [q142, q143] at c1 c2
      refine r_skip ⟨by omega, fun c hc _ => k1 c (by omega) (by omega),
        Or.inr ⟨fun g => g.1 (show st a = st b by omega), k1 138 (by omega) (by omega),
          k1 150 (by omega) (by omega), k1 151 (by omega) (by omega)⟩⟩
    · rw [q142, q143] at c1 c2
      refine r_mono (hboth (by omega)) (fun t τ' h => ⟨by have := h.1; omega, h.2⟩)
  · rw [q142, q143] at c1
    refine r_mono (hboth (by omega)) (fun t τ' h => ⟨by have := h.1; omega, h.2⟩)

theorem chk_search_spec {n V H0 P : ℕ} {es : List (ℕ × ℕ)} {st : ℕ → ℕ} {u : ℕ → ℤ} {σ : Regs}
    (S : SPre n V H0 P es st u σ) (h132 : σ 132 = (P : ℤ)) (h133 : σ 133 = (es.length : ℤ))
    (ex : ∃ e ∈ es, GoodE st u e) :
    Runs V search σ (fun t σ' => t ≤ 40 * es.length + 10 ∧ SKeep σ σ' ∧
      ∃ e ∈ es, GoodE st u e ∧ σ' 150 = (e.1 : ℤ) ∧ σ' 151 = (e.2 : ℤ)) := by
  have hbase := S.base
  have htop := S.top
  have hbd := S.bound
  unfold search
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update (update (update σ 136 0) 137 (P : ℤ)) 138 0 :=
    ⟨_, rfl⟩
  have e0 : update (update (update σ 136 0) 137 (update σ 136 0 132)) 138 0 = σ1 := by
    rw [hσ1, update_of_ne (by omega), h132]
  rw [e0]
  have e1 : ∀ c, c ≠ 136 → c ≠ 137 → c ≠ 138 → σ1 c = σ c := by
    intro c c1 c2 c3
    rw [hσ1]
    simp only [update_of_ne c1, update_of_ne c2, update_of_ne c3]
  have k1 : SKeep σ σ1 := fun c hc => e1 c (by omega) (by omega) (by omega)
  refine r_mono (r_count (c := 30) (N := es.length) (fun i τ => i ≤ es.length ∧ SKeep σ τ ∧
      τ 137 = ((P + 2 * i : ℕ) : ℤ) ∧ τ 133 = (es.length : ℤ) ∧
      ((τ 138 = 0 ∧ ∀ e ∈ es.take i, ¬ GoodE st u e) ∨
        (τ 138 = 1 ∧ ∃ e ∈ es, GoodE st u e ∧ τ 150 = (e.1 : ℤ) ∧ τ 151 = (e.2 : ℤ))))
    (Q := fun t σ' => t ≤ es.length * 32 + 1 ∧ SKeep σ σ' ∧
      ∃ e ∈ es, GoodE st u e ∧ σ' 150 = (e.1 : ℤ) ∧ σ' 151 = (e.2 : ℤ))
    ?_ (by rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [e1 133 (by omega) (by omega) (by omega)]; exact h133) ?_ ?_)
    (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
  · refine ⟨by omega, k1, ?_, ?_, Or.inl ⟨?_, by simp⟩⟩
    · rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; simp
    · rw [e1 133 (by omega) (by omega) (by omega)]; exact h133
    · rw [hσ1, update_self]
  · rintro i hi τ ⟨_, kτ, t137, t133, hinv⟩ t136 _
    obtain ⟨e, he⟩ : ∃ e, e = es[i]'hi := ⟨_, rfl⟩
    have hemem : e ∈ es := he ▸ List.getElem_mem hi
    obtain ⟨he1, he2⟩ := S.lt e hemem
    have hsplit : es = es.take i ++ e :: es.drop (i + 1) := by
      rw [he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hps : pairs es = pairs (es.take i) ++ e.1 :: e.2 :: pairs (es.drop (i + 1)) := by
      conv_lhs => rw [hsplit]
      simp [pairs]
    have htl : (pairs (es.take i)).length = 2 * i := by
      rw [pairs_length, List.length_take, Nat.min_eq_left (by omega)]
    have inp : Seg τ P (pairs es) := S.inp.congr (fun b b1 b2 => by
      rw [pairs_length] at b2
      exact kτ b (by omega))
    obtain ⟨p, hp⟩ : ∃ p, p = P + 2 * i := ⟨_, rfl⟩
    rw [← hp] at t137
    have v1 : τ p = (e.1 : ℤ) :=
      inp.get (pre := pairs (es.take i)) (post := e.2 :: pairs (es.drop (i + 1)))
        (by rw [hps]) (by rw [htl]; exact hp)
    have v2 : τ (p + 1) = (e.2 : ℤ) :=
      inp.get (pre := pairs (es.take i) ++ [e.1]) (post := pairs (es.drop (i + 1)))
        (by rw [hps]; simp) (by rw [List.length_append, List.length_singleton, htl]; omega)
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [kτ 3 (by omega)]; exact S.r3
    have etake : es.take (i + 1) = es.take i ++ [e] := by
      rw [List.take_succ_eq_append_getElem hi, ← he]
    unfold searchBody
    refine r_seq (r_loadN p (e.1 : ℤ) t137 v1 ?_)
    refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, t137])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
    refine r_seq (r_loadN (p + 1) (e.2 : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, v2]) ?_)
    refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1 : Regs, τ1 = update (update (update (update τ 140 (e.1 : ℤ)) 137
        ((p + 1 : ℕ) : ℤ)) 141 (e.2 : ℤ)) 137 ((p + 1 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have f1 : ∀ c, c ≠ 137 → c ≠ 140 → c ≠ 141 → τ1 c = τ c := by
      intro c c1 c2 c3
      rw [hτ1]
      simp only [update_of_ne c1, update_of_ne c2, update_of_ne c3]
    have q137 : τ1 137 = ((P + 2 * (i + 1) : ℕ) : ℤ) := by
      rw [hτ1, update_self]; congr 1; omega
    have q140 : τ1 140 = (e.1 : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q141 : τ1 141 = (e.2 : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have kk1 : SKeep σ τ1 := fun c hc => by
      rw [f1 c (by omega) (by omega) (by omega)]; exact kτ c hc
    have q19 : τ1 19 = ((0 : ℕ) : ℤ) := by rw [kk1 19 (by omega)]; exact S.r19
    have hif : Runs V (.ifle 138 19 test .skip) τ1 (fun t τ' => t ≤ 25 ∧ SKeep σ τ' ∧
        τ' 136 = τ1 136 ∧ τ' 137 = τ1 137 ∧ τ' 133 = τ1 133 ∧ τ' 3 = τ1 3 ∧
        ((τ' 138 = 0 ∧ ∀ e ∈ es.take (i + 1), ¬ GoodE st u e) ∨
          (τ' 138 = 1 ∧ ∃ e ∈ es, GoodE st u e ∧ τ' 150 = (e.1 : ℤ) ∧ τ' 151 = (e.2 : ℤ)))) := by
      have f138 : τ1 138 = τ 138 := f1 138 (by omega) (by omega) (by omega)
      refine r_ifle (fun c => ?_) (fun c => ?_)
      · rw [f138, q19] at c
        rcases hinv with ⟨h0, hn⟩ | ⟨h1, _⟩
        swap
        · rw [h1] at c; simp at c
        refine r_mono (test_spec S kk1 he1 he2 q140 q141) ?_
        rintro t τ' ⟨ht, kk, hres⟩
        have kk' : SKeep σ τ' := fun a ha => by
          rw [kk a (by omega) (by omega)]; exact kk1 a ha
        refine ⟨by omega, kk', kk 136 (by omega) (by omega), kk 137 (by omega) (by omega),
          kk 133 (by omega) (by omega), kk 3 (by omega) (by omega), ?_⟩
        rcases hres with ⟨g, a, b, c'⟩ | ⟨ng, a, _, _⟩
        · exact Or.inr ⟨a, e, hemem, g, b, c'⟩
        · refine Or.inl ⟨by rw [a, f138]; exact h0, fun x hx => ?_⟩
          rw [etake, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · exact hn x hx
          · exact hx ▸ ng
      · rw [f138, q19] at c
        rcases hinv with ⟨h0, _⟩ | ⟨h1, x, hx, g, a, b⟩
        · rw [h0] at c; simp at c
        refine r_skip ⟨by omega, kk1, rfl, rfl, rfl, rfl, Or.inr ⟨by rw [f138]; exact h1, x, hx, g,
          by rw [f1 150 (by omega) (by omega) (by omega)]; exact a,
          by rw [f1 151 (by omega) (by omega) (by omega)]; exact b⟩⟩
    refine r_seq (r_mono hif ?_)
    rintro t τ2 ⟨ht, kk2, a136, a137, a133, a3, hinv'⟩
    have s136 : τ2 136 = (i : ℤ) := by rw [a136, f1 136 (by omega) (by omega) (by omega)]; exact t136
    have s3 : τ2 3 = ((1 : ℕ) : ℤ) := by rw [a3, f1 3 (by omega) (by omega) (by omega)]; exact t3
    refine r_addN i 1 s136 s3 (by omega) ?_
    obtain ⟨τ3, hτ3⟩ : ∃ τ3 : Regs, τ3 = update τ2 136 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ3]
    have f3 : ∀ c, c ≠ 136 → τ3 c = τ2 c := fun c hc => by rw [hτ3, update_of_ne hc]
    have s133 : τ3 133 = (es.length : ℤ) := by
      rw [f3 133 (by omega), a133, f1 133 (by omega) (by omega) (by omega)]; exact t133
    refine ⟨by omega, ⟨by omega, fun c hc => by rw [f3 c (by omega)]; exact kk2 c hc,
      by rw [f3 137 (by omega), a137]; exact q137, s133, ?_⟩, by rw [hτ3, update_self], s133⟩
    rw [f3 138 (by omega), f3 150 (by omega), f3 151 (by omega)]
    exact hinv'
  · rintro t τ ht ⟨_, kτ, _, _, hinv⟩ _ _
    refine ⟨by omega, kτ, ?_⟩
    rcases hinv with ⟨_, hn⟩ | ⟨_, h⟩
    · obtain ⟨e, he, g⟩ := ex
      rw [List.take_length] at hn
      exact absurd g (hn e he)
    · exact h

end MinDegST.F13
end

theorem solution : type_of% @MinDegST.F13.chk_search_spec := @MinDegST.F13.chk_search_spec
