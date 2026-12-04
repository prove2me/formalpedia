-- Prove2me | solution 1 for MinDegST.Red.edges_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:31:19.000303+00:00
-- url     : https://prove2.me/submissions/12f5743e-96b1-445d-9424-cc5bc63be3b4

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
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

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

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

theorem pairs_append (a b : List (ℕ × ℕ)) : pairs (a ++ b) = pairs a ++ pairs b := by
  simp [pairs]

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
/-! The edge loops do not write above the heap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

end MinDegST.Red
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

theorem Seg.snoc2 {σ σ' : Regs} {a x y : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) (hx : σ' (a + l.length) = (x : ℤ))
    (hy : σ' (a + l.length + 1) = (y : ℤ)) : Seg σ' a (l ++ [x, y]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases h1 : i < l.length
  · rw [List.getElem_append_left h1, e _ (by omega) (by omega)]
    exact h i h1
  · rw [List.getElem_append_right (by omega)]
    by_cases h2 : i = l.length
    · subst h2
      simpa using hx
    · have h3 : i = l.length + 1 := by omega
      subst h3
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [← Nat.add_assoc]
      exact hy

section
variable {n H0 V W k u : ℕ} {X Y A dF : ℕ → ℕ}

end

/-! ## The kept forest edges -/

theorem kept_snoc (dl : ℕ → ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    kept dl (es ++ [e]) = kept dl es ++ if Deleted dl e then [] else [e] := by
  unfold kept
  by_cases h : Deleted dl e <;> simp [h]

theorem chk_edges_spec {n V D P O m w0 : ℕ} {dl : ℕ → ℕ} {es : List (ℕ × ℕ)} {pre : List ℕ}
    {σ : Regs} (E : EPre n V D P m dl es σ) (h22 : σ 22 = ((O + pre.length : ℕ) : ℤ))
    (hout : Seg σ O pre) (hP : 128 ≤ P) (hPD : P + 2 * m ≤ D) (hDO : D + n ≤ O) (hD : 128 ≤ D)
    (hV : O + pre.length + 2 * m + n + 10 ≤ V) (h111 : σ 111 = (P : ℤ)) (_hw : w0 = 0) :
    Runs V edges σ (fun t σ' => t ≤ 30 * m + 10 ∧
      (∀ a, a ≠ 22 → a ≠ 111 → a ≠ 113 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length →
        σ' a = σ a) ∧
      σ' 22 = ((O + (pre ++ pairs (kept dl es)).length : ℕ) : ℤ) ∧
      Seg σ' O (pre ++ pairs (kept dl es))) := by
  have h3 := E.r3
  have hlen := E.len
  have hmV : m ≤ V := by omega
  unfold edges
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update σ 113 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 113 → σ1 a = σ a := fun a ha => by rw [hσ1, update_of_ne ha]
  have klen : ∀ i, (pairs (kept dl (es.take i))).length ≤ 2 * i := by
    intro i
    rw [pairs_length]
    refine Nat.mul_le_mul_left 2 (le_trans (List.length_filter_le _ _) ?_)
    exact List.length_take_le _ _
  refine r_mono (r_count (c := 25) (N := m) (fun i τ => i ≤ m ∧
      (∀ a, a ≠ 22 → a ≠ 111 → a ≠ 113 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length → τ a = σ a) ∧
      τ 111 = ((P + 2 * i : ℕ) : ℤ) ∧
      τ 22 = ((O + (pre ++ pairs (kept dl (es.take i))).length : ℕ) : ℤ) ∧
      Seg τ O (pre ++ pairs (kept dl (es.take i))))
    (Q := fun t σ' => t ≤ m * 27 + 1 ∧
      (∀ a, a ≠ 22 → a ≠ 111 → a ≠ 113 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length →
        σ' a = σ a) ∧
      σ' 22 = ((O + (pre ++ pairs (kept dl es)).length : ℕ) : ℤ) ∧
      Seg σ' O (pre ++ pairs (kept dl es)))
    ?_ (by rw [hσ1, update_self]; try simp) (by rw [k1 112 (by omega)]; exact E.r112) ?_ ?_)
    (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
  · have e : kept dl (es.take 0) = [] := by simp [kept]
    rw [e]
    refine ⟨by omega, fun a _ _ a3 _ _ => k1 a a3, by rw [k1 111 (by omega)]; simpa using h111,
      ?_, ?_⟩
    · rw [k1 22 (by omega)]; simpa [pairs] using h22
    · simpa [pairs] using hout.congr (fun b h1 _ => k1 b (by omega))
  · rintro i hi τ ⟨_, kτ, t111, t22, tout⟩ t113 t112
    obtain ⟨e, he⟩ : ∃ e, e = es[i]'(by omega) := ⟨_, rfl⟩
    have hemem : e ∈ es := he ▸ List.getElem_mem _
    obtain ⟨he1, he2⟩ := E.lt e hemem
    have hsplit : es = es.take i ++ e :: es.drop (i + 1) := by
      rw [he, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
    have hps : pairs es = pairs (es.take i) ++ e.1 :: e.2 :: pairs (es.drop (i + 1)) := by
      conv_lhs => rw [hsplit]
      simp [pairs]
    have htl : (pairs (es.take i)).length = 2 * i := by
      rw [pairs_length, List.length_take, Nat.min_eq_left (by omega)]
    have kreg : ∀ a, a ≠ 22 → a ≠ 111 → a ≠ 113 → a < 123 → τ a = σ a := fun a a1 a2 a3 a4 =>
      kτ a a1 a2 a3 (Or.inl a4) (by omega)
    have inp : ∀ b, P ≤ b → b < P + 2 * m → τ b = σ b := fun b b1 b2 =>
      kτ b (by omega) (by omega) (by omega) (by omega) (by omega)
    have inpτ : Seg τ P (pairs es) := E.inp.congr (fun b b1 b2 => by
      rw [pairs_length, hlen] at b2
      exact inp b b1 b2)
    obtain ⟨p, hp⟩ : ∃ p, p = P + 2 * i := ⟨_, rfl⟩
    rw [← hp] at t111
    have v1 : τ p = (e.1 : ℤ) :=
      inpτ.get (pre := pairs (es.take i)) (post := e.2 :: pairs (es.drop (i + 1)))
        (by rw [hps]) (by rw [htl]; exact hp)
    have v2 : τ (p + 1) = (e.2 : ℤ) :=
      inpτ.get (pre := pairs (es.take i) ++ [e.1]) (post := pairs (es.drop (i + 1)))
        (by rw [hps]; simp) (by rw [List.length_append, List.length_singleton, htl]; omega)
    have dτ : ∀ v < n, τ (D + v) = (dl v : ℤ) := fun v hv => by
      rw [kτ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact E.del v hv
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by
      rw [kreg 3 (by omega) (by omega) (by omega) (by omega)]; exact h3
    have t104 : τ 104 = (D : ℤ) := by
      rw [kreg 104 (by omega) (by omega) (by omega) (by omega)]; exact E.r104
    have hd1 := E.dl_le e.1 he1
    have hd2 := E.dl_le e.2 he2
    have hkl := klen i
    obtain ⟨w, hwd⟩ : ∃ w, w = O + (pre ++ pairs (kept dl (es.take i))).length := ⟨_, rfl⟩
    rw [← hwd] at t22
    have hwO : w = O + pre.length + (pairs (kept dl (es.take i))).length := by
      rw [hwd, List.length_append, Nat.add_assoc]
    have hwV : w + 2 ≤ V := by omega
    have etake : es.take (i + 1) = es.take i ++ [e] := by
      rw [List.take_succ_eq_append_getElem (by omega), ← he]
    unfold eBody
    refine r_seq (r_loadN p (e.1 : ℤ) t111 v1 ?_)
    refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, t111])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
    refine r_seq (r_loadN (p + 1) (e.2 : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, v2]) ?_)
    refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
    refine r_seq (r_addN D e.1 (by simp (disch := omega) only [update_of_ne, t104])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (D + e.1) (dl e.1 : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]; exact dτ e.1 he1) ?_)
    refine r_seq (r_addN e.2 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1 : Regs, τ1 = update (update (update (update (update (update (update τ
        125 (e.1 : ℤ)) 111 ((p + 1 : ℕ) : ℤ)) 126 (e.2 : ℤ)) 111 ((p + 1 + 1 : ℕ) : ℤ)) 123
        ((D + e.1 : ℕ) : ℤ)) 127 (dl e.1 : ℤ)) 124 ((e.2 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have k1' : ∀ a, a ≠ 111 → (a < 123 ∨ 128 ≤ a) → τ1 a = τ a := by
      intro a a1 a2
      have b : a ≠ 123 ∧ a ≠ 124 ∧ a ≠ 125 ∧ a ≠ 126 ∧ a ≠ 127 := by
        clear * - a2
        omega
      obtain ⟨b1, b2, b3, b4, b5⟩ := b
      rw [hτ1]
      simp only [update_of_ne a1, update_of_ne b1, update_of_ne b2, update_of_ne b3,
        update_of_ne b4, update_of_ne b5]
    have q125 : τ1 125 = (e.1 : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q126 : τ1 126 = (e.2 : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q127 : τ1 127 = (dl e.1 : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q124 : τ1 124 = ((e.2 + 1 : ℕ) : ℤ) := by rw [hτ1, update_self]
    have q111 : τ1 111 = ((P + 2 * (i + 1) : ℕ) : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
      rw [hp]; congr 1
    -- the test and the output
    have hif : Runs V (.ifle 127 124 (.ifle 124 127 .skip eTest) eTest) τ1 (fun t σ' => t ≤ 14 ∧
        (∀ a, a ≠ 22 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length → σ' a = τ1 a) ∧
        σ' 111 = τ1 111 ∧ σ' 113 = τ1 113 ∧ σ' 112 = τ1 112 ∧ σ' 3 = τ1 3 ∧
        σ' 22 = ((O + (pre ++ pairs (kept dl (es.take (i + 1)))).length : ℕ) : ℤ) ∧
        Seg σ' O (pre ++ pairs (kept dl (es.take (i + 1))))) := by
      have tout1 : Seg τ1 O (pre ++ pairs (kept dl (es.take i))) :=
        tout.congr (fun b b1 _ => k1' b (by omega) (by omega))
      have t1_22 : τ1 22 = (w : ℤ) := by rw [k1' 22 (by omega) (by omega)]; exact t22
      have hdel : Deleted dl e → ∀ σ' : Regs, (∀ a, a ≠ 123 → a ≠ 124 → a ≠ 127 → σ' a = τ1 a) →
          ∀ t ≤ 14, t ≤ 14 ∧
          (∀ a, a ≠ 22 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length → σ' a = τ1 a) ∧
          σ' 111 = τ1 111 ∧ σ' 113 = τ1 113 ∧ σ' 112 = τ1 112 ∧ σ' 3 = τ1 3 ∧
          σ' 22 = ((O + (pre ++ pairs (kept dl (es.take (i + 1)))).length : ℕ) : ℤ) ∧
          Seg σ' O (pre ++ pairs (kept dl (es.take (i + 1)))) := by
        intro hd σ' kk t ht
        have ek : kept dl (es.take (i + 1)) = kept dl (es.take i) := by
          rw [etake, kept_snoc, if_pos hd, List.append_nil]
        rw [ek]
        refine ⟨ht, fun a _ a2 _ => kk a (by omega) (by omega) (by omega),
          kk 111 (by omega) (by omega) (by omega), kk 113 (by omega) (by omega) (by omega),
          kk 112 (by omega) (by omega) (by omega), kk 3 (by omega) (by omega) (by omega), ?_,
          tout1.congr (fun b b1 _ => kk b (by omega) (by omega) (by omega))⟩
        rw [kk 22 (by omega) (by omega) (by omega), t1_22, hwd]
      have htest : ∀ τ2 : Regs, (∀ a, a ≠ 123 → a ≠ 124 → a ≠ 127 → τ2 a = τ1 a) →
          dl e.1 ≠ e.2 + 1 → Runs V eTest τ2 (fun t σ' => t ≤ 10 ∧
          (∀ a, a ≠ 22 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length → σ' a = τ1 a) ∧
          σ' 111 = τ1 111 ∧ σ' 113 = τ1 113 ∧ σ' 112 = τ1 112 ∧ σ' 3 = τ1 3 ∧
          σ' 22 = ((O + (pre ++ pairs (kept dl (es.take (i + 1)))).length : ℕ) : ℤ) ∧
          Seg σ' O (pre ++ pairs (kept dl (es.take (i + 1))))) := by
        intro τ2 kk hne
        have s104 : τ2 104 = (D : ℤ) := by
          rw [kk 104 (by omega) (by omega) (by omega), k1' 104 (by omega) (by omega)]; exact t104
        have s126 : τ2 126 = (e.2 : ℤ) := by
          rw [kk 126 (by omega) (by omega) (by omega)]; exact q126
        have s125 : τ2 125 = (e.1 : ℤ) := by
          rw [kk 125 (by omega) (by omega) (by omega)]; exact q125
        have s3 : τ2 3 = ((1 : ℕ) : ℤ) := by
          rw [kk 3 (by omega) (by omega) (by omega), k1' 3 (by omega) (by omega)]; exact t3
        have s22 : τ2 22 = (w : ℤ) := by
          rw [kk 22 (by omega) (by omega) (by omega)]; exact t1_22
        have sd : τ2 (D + e.2) = (dl e.2 : ℤ) := by
          rw [kk _ (by omega) (by omega) (by omega), k1' _ (by omega) (by omega)]
          exact dτ _ he2
        unfold eTest
        refine r_seq (r_addN D e.2 s104 s126 (by omega) ?_)
        refine r_seq (r_loadN (D + e.2) (dl e.2 : ℤ) (update_self ..)
          (by simp (disch := omega) only [update_of_ne, sd]) ?_)
        refine r_seq (r_addN e.1 1 (by simp (disch := omega) only [update_of_ne, s125])
          (by simp (disch := omega) only [update_of_ne, s3]) (by omega) ?_)
        obtain ⟨τ3, hτ3⟩ : ∃ τ3 : Regs, τ3 = update (update (update τ2 123
            ((D + e.2 : ℕ) : ℤ)) 127 (dl e.2 : ℤ)) 124 ((e.1 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
        rw [← hτ3]
        have k3 : ∀ a, a ≠ 123 → a ≠ 124 → a ≠ 127 → τ3 a = τ1 a := by
          intro a a1 a2 a3
          rw [hτ3, update_of_ne a2, update_of_ne a3, update_of_ne a1]
          exact kk a a1 a2 a3
        have r127 : τ3 127 = (dl e.2 : ℤ) := by
          rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self]
        have r124 : τ3 124 = ((e.1 + 1 : ℕ) : ℤ) := by rw [hτ3, update_self]
        have hkeep : ¬ Deleted dl e → Runs V keepEdge τ3 (fun t σ' => t ≤ 4 ∧
            (∀ a, a ≠ 22 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length → σ' a = τ1 a) ∧
            σ' 111 = τ1 111 ∧ σ' 113 = τ1 113 ∧ σ' 112 = τ1 112 ∧ σ' 3 = τ1 3 ∧
            σ' 22 = ((O + (pre ++ pairs (kept dl (es.take (i + 1)))).length : ℕ) : ℤ) ∧
            Seg σ' O (pre ++ pairs (kept dl (es.take (i + 1))))) := by
          intro hk
          have u22 : τ3 22 = (w : ℤ) := by
            rw [k3 22 (by omega) (by omega) (by omega)]; exact t1_22
          have u125 : τ3 125 = (e.1 : ℤ) := by
            rw [k3 125 (by omega) (by omega) (by omega)]; exact q125
          have u126 : τ3 126 = (e.2 : ℤ) := by
            rw [k3 126 (by omega) (by omega) (by omega)]; exact q126
          have u3 : τ3 3 = ((1 : ℕ) : ℤ) := by
            rw [k3 3 (by omega) (by omega) (by omega), k1' 3 (by omega) (by omega)]; exact t3
          unfold keepEdge
          refine r_seq (r_storeN w (e.1 : ℤ) u22 u125 ?_)
          refine r_seq (r_addN w 1 (by simp (disch := omega) only [update_of_ne, u22])
            (by simp (disch := omega) only [update_of_ne, u3]) (by omega) ?_)
          refine r_seq (r_storeN (w + 1) (e.2 : ℤ) (update_self ..)
            (by simp (disch := omega) only [update_of_ne, u126]) ?_)
          refine r_addN (w + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
            (by simp (disch := omega) only [update_of_ne, u3]) (by omega) ?_
          obtain ⟨τ4, hτ4⟩ : ∃ τ4 : Regs, τ4 = update (update (update (update τ3 w (e.1 : ℤ)) 22
              ((w + 1 : ℕ) : ℤ)) (w + 1) (e.2 : ℤ)) 22 ((w + 1 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
          rw [← hτ4]
          have k4 : ∀ a, a ≠ 22 → a ≠ w → a ≠ w + 1 → τ4 a = τ3 a := by
            intro a a1 a2 a3
            rw [hτ4, update_of_ne a1, update_of_ne a3, update_of_ne a1, update_of_ne a2]
          have ek : pairs (kept dl (es.take (i + 1)))
              = pairs (kept dl (es.take i)) ++ [e.1, e.2] := by
            rw [etake, kept_snoc, if_neg hk, pairs_append]
            rfl
          rw [ek, ← List.append_assoc]
          have k41 : ∀ a, a ≠ 22 → a ≠ w → a ≠ w + 1 → (a < 123 ∨ 128 ≤ a) → τ4 a = τ1 a := by
            intro a a1 a2 a3 a4
            rw [k4 a a1 a2 a3]
            refine k3 a ?_ ?_ ?_ <;> (clear * - a4; omega)
          refine ⟨by omega, fun a a1 a2 a3 => k41 a a1 (by omega) (by omega) a2,
            k41 111 (by omega) (by omega) (by omega) (by omega),
            k41 113 (by omega) (by omega) (by omega) (by omega),
            k41 112 (by omega) (by omega) (by omega) (by omega),
            k41 3 (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
          · rw [hτ4, update_self, hwd]
            congr 1
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · have o0 : τ4 w = (e.1 : ℤ) := by
              rw [hτ4]; simp (disch := omega) only [update_of_ne, update_self]
            have o1 : τ4 (w + 1) = (e.2 : ℤ) := by
              rw [hτ4]; simp (disch := omega) only [update_of_ne, update_self]
            refine Seg.snoc2 tout1 (fun b b1 b2 => ?_) (by rw [← hwd]; exact o0)
              (by rw [← hwd]; exact o1)
            rw [← hwd] at b2
            exact k41 b (by omega) (by omega) (by omega) (by omega)
        have hskip : Deleted dl e → ∀ t ≤ 10, t ≤ 10 ∧
            (∀ a, a ≠ 22 → (a < 123 ∨ 128 ≤ a) → a < O + pre.length → τ3 a = τ1 a) ∧
            τ3 111 = τ1 111 ∧ τ3 113 = τ1 113 ∧ τ3 112 = τ1 112 ∧ τ3 3 = τ1 3 ∧
            τ3 22 = ((O + (pre ++ pairs (kept dl (es.take (i + 1)))).length : ℕ) : ℤ) ∧
            Seg τ3 O (pre ++ pairs (kept dl (es.take (i + 1)))) := by
          intro hd t ht
          obtain ⟨_, a, b, c, d, f, g, h⟩ := hdel hd τ3 k3 0 (by omega)
          exact ⟨ht, a, b, c, d, f, g, h⟩
        refine r_ifle (fun c1 => ?_) (fun c1 => ?_)
        · refine r_ifle (fun c2 => ?_) (fun c2 => ?_)
          · refine r_skip (hskip (Or.inr ?_) _ (by omega))
            rw [r127, r124] at c1 c2
            omega
          · have hk : ¬ Deleted dl e := by
              rintro (h | h)
              · exact hne h
              · rw [r127, r124, h] at c2
                exact c2 le_rfl
            refine r_mono (hkeep hk) (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
        · have hk : ¬ Deleted dl e := by
            rintro (h | h)
            · exact hne h
            · rw [r127, r124, h] at c1
              exact c1 le_rfl
          refine r_mono (hkeep hk) (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
      refine r_ifle (fun c1 => ?_) (fun c1 => ?_)
      · refine r_ifle (fun c2 => ?_) (fun c2 => ?_)
        · refine r_skip (hdel (Or.inl ?_) τ1 (fun _ _ _ _ => rfl) _ (by omega))
          rw [q127, q124] at c1 c2
          omega
        · have hne : dl e.1 ≠ e.2 + 1 := by
            intro h
            rw [q127, q124, h] at c2
            exact c2 le_rfl
          refine r_mono (htest τ1 (fun _ _ _ _ => rfl) hne)
            (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
      · have hne : dl e.1 ≠ e.2 + 1 := by
          intro h
          rw [q127, q124, h] at c1
          exact c1 le_rfl
        refine r_mono (htest τ1 (fun _ _ _ _ => rfl) hne)
          (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
    refine r_seq (r_mono hif ?_)
    rintro t τ5 ⟨ht, kk, f111, f113, f112, f3, f22, fout⟩
    have s113 : τ5 113 = (i : ℤ) := by rw [f113, k1' 113 (by omega) (by omega)]; exact t113
    have s3 : τ5 3 = ((1 : ℕ) : ℤ) := by rw [f3, k1' 3 (by omega) (by omega)]; exact t3
    refine r_addN i 1 s113 s3 (by omega) ?_
    obtain ⟨τ6, hτ6⟩ : ∃ τ6 : Regs, τ6 = update τ5 113 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ6]
    have k6 : ∀ a, a ≠ 113 → τ6 a = τ5 a := fun a ha => by rw [hτ6, update_of_ne ha]
    refine ⟨by clear * - ht; omega, ⟨by omega, ?_, ?_, ?_, ?_⟩, by rw [hτ6, update_self], ?_⟩
    · intro a a1 a2 a3 a4 a5
      rw [k6 a a3, kk a a1 a4 a5, k1' a a2 a4]
      exact kτ a a1 a2 a3 a4 a5
    · rw [k6 111 (by omega), f111]; exact q111
    · rw [k6 22 (by omega)]; exact f22
    · exact fout.congr (fun b b1 _ => k6 b (by omega))
    · rw [k6 112 (by omega), f112, k1' 112 (by omega) (by omega)]; exact t112
  · rintro t τ ht ⟨_, kτ, _, t22, tout⟩ _ _
    have e : es.take m = es := by rw [← hlen, List.take_length]
    rw [e] at t22 tout
    exact ⟨by omega, kτ, t22, tout⟩

/-! ## The length cell -/

end MinDegST.Red
end

theorem solution : type_of% @MinDegST.Red.chk_edges_spec := @MinDegST.Red.chk_edges_spec
