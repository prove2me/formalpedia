-- Prove2me | solution 1 for MinDegST.Chains.mainBfs_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:46:48.065642+00:00
-- url     : https://prove2.me/submissions/3d89dfa0-55d7-4b47-8677-8765c0a78f5b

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
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
import Theorems.hex_6c.hex_04.Thm_MinDegST_Chains_upd_spec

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

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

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

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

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
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

theorem addEdge_length (g : ℕ → List ℕ) (a b v : ℕ) :
    (addEdge g a b v).length = (g v).length + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  unfold addEdge
  by_cases hb : v = b
  · subst hb
    by_cases ha : v = a
    · subst ha; simp
    · simp [ha]
  · by_cases ha : v = a
    · subst ha; simp [hb]
    · simp [ha, hb]

theorem mem_addEdge (g : ℕ → List ℕ) (a b v w : ℕ) :
    w ∈ addEdge g a b v ↔ w ∈ g v ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  unfold addEdge
  by_cases hb : v = b
  · subst hb
    by_cases ha : v = a
    · subst ha; simp [or_comm]
    · simp [ha, or_comm]
  · by_cases ha : v = a
    · subst ha; simp [hb, or_comm]
    · simp [ha, hb]

theorem nbrFrom_snoc (g : ℕ → List ℕ) (e : ℕ × ℕ) (es) :
    nbrFrom g (es ++ [e]) = addEdge (nbrFrom g es) e.1 e.2 := by
  simp [nbrFrom]

theorem mem_nbr (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ nbr es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  unfold nbr
  induction es using List.reverseRecOn with
  | nil => simp [nbrFrom]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    rw [nbrFrom_snoc, mem_addEdge, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

theorem nbr_symm (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ nbr es v ↔ v ∈ nbr es w := by
  rw [mem_nbr, mem_nbr, or_comm]

theorem nbr_snoc_length (es : List (ℕ × ℕ)) (e : ℕ × ℕ) (v : ℕ) :
    (nbr (es ++ [e]) v).length =
      (nbr es v).length + (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) := by
  unfold nbr
  rw [nbrFrom_snoc, addEdge_length]

theorem nbr_sum_le (es : List (ℕ × ℕ)) (s : Finset ℕ) :
    ∑ v ∈ s, (nbr es v).length ≤ 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [nbr, nbrFrom]
  | append_singleton es e ih =>
    simp only [nbr_snoc_length, Finset.sum_add_distrib, List.length_append, List.length_singleton]
    rw [Finset.sum_ite_eq' s e.1, Finset.sum_ite_eq' s e.2]
    split <;> split <;> omega

theorem nbr_lt {es : List (ℕ × ℕ)} {n : ℕ} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {v w : ℕ}
    (hw : w ∈ nbr es v) : w < n := by
  rcases (mem_nbr _ _ _).1 hw with h1 | h1
  · exact (h _ h1).2
  · exact (h _ h1).1

theorem LL.mono {σ σ' : Regs} {lo free free' : ℕ} (hf : free ≤ free')
    (e : ∀ x, lo ≤ x → x < free → σ' x = σ x) :
    ∀ {l : List ℕ} {p : ℕ}, LL σ lo free p l → LL σ' lo free' p l := by
  intro l
  induction l with
  | nil => intro p h; exact h
  | cons v t ih =>
    rintro p ⟨h1, h2, h3, nx, h4, h5⟩
    refine ⟨h1, by omega, ?_, nx, ?_, ih h5⟩
    · rw [e p h1 (by omega)]; exact h3
    · rw [e (p + 1) (by omega) (by omega)]; exact h4

theorem Lists.frame {σ σ' : Regs} {h n lo free : ℕ} {g : ℕ → List ℕ}
    (hl : Lists σ h n lo free g) (e1 : ∀ x, h ≤ x → x < h + n → σ' x = σ x)
    (e2 : ∀ x, lo ≤ x → x < free → σ' x = σ x) : Lists σ' h n lo free g := by
  intro v hv
  obtain ⟨p, hp, hll⟩ := hl v hv
  exact ⟨p, by rw [e1 _ (by omega) (by omega)]; exact hp, hll.mono le_rfl e2⟩

theorem Arr.frame {σ σ' : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f)
    (e : ∀ x, a ≤ x → x < a + len → σ' x = σ x) : Arr σ' a len f := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Arr.update {σ : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f) (i v : ℕ) :
    Arr (Function.update σ (a + i) (v : ℤ)) a len (Function.update f i v) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne (by omega), update_of_ne e]; exact h j hj

theorem nodup_length_le {l : List ℕ} {n : ℕ} (h : l.Nodup) (hlt : ∀ v ∈ l, v < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h]
  have : l.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
  simpa using Finset.card_le_card this

/-- **Traversal of a linked list** by `while 0 < R[pr]`. -/
theorem r_list {V pr lo free c : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop} {l : List ℕ}
    {p : ℕ} (I : List ℕ → Regs → Prop) (hlo : 0 < lo) (h0 : I [] σ) (hp : σ pr = (p : ℤ))
    (h11 : σ 11 = ((0 : ℕ) : ℤ)) (hl : LL σ lo free p l)
    (hstep : ∀ (done : List ℕ) (v : ℕ) (rest : List ℕ) (τ : Regs) (q nx : ℕ), l = done ++ v :: rest → I done τ → τ pr = (q : ℤ) →
      lo ≤ q → q + 2 ≤ free → τ q = (v : ℤ) → τ (q + 1) = (nx : ℤ) →
      τ 11 = ((0 : ℕ) : ℤ) →
      Runs V body τ (fun k σ' => k ≤ c ∧ I (done ++ [v]) σ' ∧ σ' pr = (nx : ℤ) ∧
        σ' 11 = ((0 : ℕ) : ℤ) ∧ (∀ x, lo ≤ x → x < free → σ' x = τ x)))
    (hQ : ∀ k σ', k ≤ l.length * (c + 2) + 1 → I l σ' → Q k σ') :
    Runs V (.whilelt 11 pr body) σ Q := by
  refine r_whileP (fun P τ => ∃ (done rest : List ℕ) (q : ℕ), l = done ++ rest ∧ I done τ ∧ τ pr = (q : ℤ) ∧
      LL τ lo free q rest ∧ τ 11 = ((0 : ℕ) : ℤ) ∧ P = rest.length * (c + 2))
    (l.length * (c + 2)) ⟨[], l, p, rfl, h0, hp, hl, h11, rfl⟩ ?_ ?_
  · rintro P τ ⟨done, rest, q, e, hI, hq, hll, h11', rfl⟩ hlt
    rw [h11', hq] at hlt
    have q0 : 0 < q := by exact_mod_cast hlt
    cases rest with
    | nil =>
      have : q = 0 := hll
      omega
    | cons v rest =>
      obtain ⟨a, b, hv, nx, hn, htl⟩ := hll
      refine r_mono (hstep done v rest τ q nx e hI hq a b hv hn h11') ?_
      rintro k σ' ⟨hk, hI', hp', h11'', hfr⟩
      refine ⟨rest.length * (c + 2), ⟨done ++ [v], rest, nx, by simp [e], hI', hp',
        htl.mono le_rfl hfr, h11'', rfl⟩, ?_⟩
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega
  · rintro k P τ ⟨done, rest, q, e, hI, hq, hll, h11', rfl⟩ hnlt hk
    rw [h11', hq] at hnlt
    have q0 : q = 0 := by
      have : ¬ (0 < q) := by exact_mod_cast hnlt
      omega
    have : rest = [] := by
      cases rest with
      | nil => rfl
      | cons v rest =>
        have := hll.1
        omega
    subst this
    rw [List.append_nil] at e
    subst e
    refine hQ k τ ?_ hI
    simp at hk
    omega

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

theorem Good.regle {D : Data} {reg pc : ℕ → ℕ} (g : Good D reg pc) (v : ℕ) :
    reg v ≤ D.rg.length := by
  by_cases h : reg v = 0
  · omega
  · obtain ⟨j, hj, e, _⟩ := g.code.to_mem v h
    omega

section
variable {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ} {T : Tab} {ord : List ℕ} {σ σ' : Regs}

theorem BQ.len (g : Good D reg pc) (h : BQ D reg pc H T ord σ) :
    ord.length ≤ D.n + D.rg.length :=
  nodup_length_le h.nodup h.lt

theorem BQ.frame (g : Good D reg pc) (h : BQ D reg pc H T ord σ)
    (e1 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ' a = σ a) (e2 : σ' 90 = σ 90) :
    BQ D reg pc H T ord σ' := by
  have hlen := h.len g
  have hq := g.qn
  exact ⟨h.nodup, h.lt, h.mem, h.sorted, h.dle, h.two, h.snd_reg, h.snd_node,
    h.dist.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    h.down.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    h.ew.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    h.ez.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    fun i hi => by rw [e1 _ (by omega) (by omega)]; exact h.q i hi, by rw [e2]; exact h.r90⟩

theorem BQ.fresh (h : BQ D reg pc H T ord σ) {o : ℕ} (ho : o < D.n + D.rg.length)
    (h0 : T.dist o = 0) : o ∉ ord := fun hm => (h.mem o ho).1 hm h0

theorem BQ.dist_le (g : Good D reg pc) (h : BQ D reg pc H T ord σ) {o : ℕ} (ho : o ∈ ord) :
    T.dist o ≤ ord.length + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
  have := h.dle i hi
  omega

theorem sorted_snoc {f f' : ℕ → ℕ} {l : List ℕ} {o d : ℕ}
    (h : l.Pairwise (fun a b => f a ≤ f b)) (e : ∀ a ∈ l, f' a = f a) (eo : f' o = d)
    (hd : ∀ a ∈ l, f a ≤ d) : (l ++ [o]).Pairwise (fun a b => f' a ≤ f' b) := by
  rw [List.pairwise_append]
  refine ⟨h.imp_of_mem (fun ha hb hab => by rw [e _ ha, e _ hb]; exact hab), by simp, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  rw [hb, eo, e a ha]
  exact hd a ha

/-- Discover the region `j`. -/
theorem BQ.pushReg (g : Good D reg pc) (h : BQ D reg pc H T ord σ) {j d w z : ℕ}
    (hj : j < D.rg.length) (h0 : T.dist (D.n + j) = 0) (hd2 : 2 ≤ d) (hdl : d ≤ ord.length + 2)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hw : w ∈ D.rg[j]) (hz : z ∈ nbr D.es w)
    (hwit : (d = 2 ∧ Term D reg w z) ∨ (reg z = 0 ∧ z ∈ ord ∧ d = T.dist z + 1 ∧ 3 ≤ d))
    (e1 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ' a =
      update (update (update (update σ (H + 11 * D.n + (D.n + j)) (d : ℤ)) (H + 8 * D.n + j) (w : ℤ))
        (H + 9 * D.n + j) (z : ℤ)) (H + 13 * D.n + ord.length) ((D.n + j : ℕ) : ℤ) a)
    (e2 : σ' 90 = ((ord.length + 1 : ℕ) : ℤ)) :
    BQ D reg pc H ⟨update T.dist (D.n + j) d, T.down, update T.ew j w, update T.ez j z⟩
      (ord ++ [D.n + j]) σ' := by
  have hq := g.qn
  have hlen := h.len g
  have nm : D.n + j ∉ ord := h.fresh (by omega) h0
  have nd : (ord ++ [D.n + j]).Nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb e => nm (by simp at hb; subst e hb; exact ha)⟩
  have ltn : ∀ o ∈ ord ++ [D.n + j], o < D.n + D.rg.length := by
    intro o ho
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact h.lt o ho
    · omega
  have hlen' := nodup_length_le nd ltn
  rw [List.length_append, List.length_singleton] at hlen'
  have old : ∀ o ∈ ord, update T.dist (D.n + j) d o = T.dist o := fun o ho =>
    update_of_ne (fun e => nm (by rw [← e]; exact ho)) _ _
  have objne : ∀ c < D.n, obj D.n reg c ∈ ord → update T.dist (D.n + j) d (obj D.n reg c)
      = T.dist (obj D.n reg c) := fun c _ ho => old _ ho
  refine ⟨nd, ltn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    show _ ↔ update T.dist (D.n + j) d o ≠ 0
    rw [List.mem_append, List.mem_singleton, update_apply]
    split_ifs with e
    · simp [e]; omega
    · rw [h.mem o ho]; simp [e]
  · exact sorted_snoc h.sorted old (update_self _ _ _) hmax
  · intro i hi
    show update T.dist (D.n + j) d _ ≤ _
    by_cases c : i < ord.length
    · rw [List.getElem_append_left c, old _ (List.getElem_mem c)]; exact h.dle i c
    · have ei : i = ord.length := by
        rw [List.length_append, List.length_singleton] at hi; omega
      subst ei
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero, update_self]
      exact hdl
  · intro o ho
    show 2 ≤ update T.dist (D.n + j) d o
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · rw [old o ho]; exact h.two o ho
    · rw [update_self]; exact hd2
  · intro j' hj' hm
    rw [List.mem_append, List.mem_singleton] at hm
    show update T.ew j w j' ∈ _ ∧ update T.ez j z j' ∈ nbr D.es (update T.ew j w j') ∧
      ((update T.dist (D.n + j) d (D.n + j') = 2 ∧
        Term D reg (update T.ew j w j') (update T.ez j z j')) ∨
       (reg (update T.ez j z j') = 0 ∧ update T.ez j z j' ∈ ord ++ [D.n + j] ∧
        update T.dist (D.n + j) d (D.n + j') =
          update T.dist (D.n + j) d (update T.ez j z j') + 1 ∧
        3 ≤ update T.dist (D.n + j) d (D.n + j')))
    by_cases e : j' = j
    · subst e
      simp only [update_self]
      refine ⟨hw, hz, ?_⟩
      rcases hwit with hh | ⟨a, b, c, e⟩
      · exact Or.inl hh
      · refine Or.inr ⟨a, List.mem_append_left _ b, ?_, e⟩
        rw [old z b]; exact c
    · have hm' : D.n + j' ∈ ord := hm.elim id (fun e' => absurd (by omega) e)
      rw [update_of_ne e, update_of_ne e, old _ hm']
      obtain ⟨a, b, c⟩ := h.snd_reg j' hj' hm'
      refine ⟨a, b, c.imp id (fun ⟨c1, c2, c3, c4⟩ => ⟨c1, List.mem_append_left _ c2, ?_, c4⟩)⟩
      rw [old _ c2]; exact c3
  · intro v hv hm
    rw [List.mem_append, List.mem_singleton] at hm
    have hm' : v ∈ ord := hm.elim id (fun e => absurd e (by omega))
    obtain ⟨a, b, c, d', e⟩ := h.snd_node v hv hm'
    refine ⟨a, b, c, List.mem_append_left _ d', ?_⟩
    show update T.dist (D.n + j) d v = update T.dist (D.n + j) d _ + 1
    rw [old v hm', old _ d']; exact e
  · intro o ho
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega)]
    exact h.dist.update (D.n + j) d o ho
  · intro v hv
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega), update_of_ne (by omega)]
    exact h.down v hv
  · intro i hi
    show σ' (H + 8 * D.n + i) = ((update T.ew j w i : ℕ) : ℤ)
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega)]
    by_cases e : i = j
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne e]; exact h.ew i hi
  · intro i hi
    show σ' (H + 9 * D.n + i) = ((update T.ez j z i : ℕ) : ℤ)
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega)]
    by_cases e : i = j
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne e]
      exact h.ez i hi
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [e1 _ (by omega) (by omega)]
    by_cases c : i < ord.length
    · rw [List.getElem_append_left c, update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne (by omega), update_of_ne (by omega)]
      exact h.q i c
    · have ei : i = ord.length := by omega
      subst ei
      rw [update_self, List.getElem_append_right le_rfl]
      simp
  · rw [e2, List.length_append, List.length_singleton]

theorem Mono.refl (T : Tab) : Mono T T := fun _ _ => rfl

theorem Mono.trans {T T' T'' : Tab} (h : Mono T T') (h' : Mono T' T'') : Mono T T'' := fun o ho => by
  rw [h' o (by rw [h o ho]; exact ho), h o ho]

theorem Mono.upd {T : Tab} {o d : ℕ} {a b c : ℕ → ℕ} (h : T.dist o = 0) :
    Mono T ⟨update T.dist o d, a, b, c⟩ := fun x hx =>
  update_of_ne (fun e => hx (by rw [e]; exact h)) _ _

end

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

open MinDegST.Chains

variable {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}

/-- The closure property established when the object `o` is processed. -/
def Done (D : Data) (reg pc : ℕ → ℕ) (T : Tab) (o : ℕ) : Prop :=
  (o < D.n → (∀ X, pc o = X + 2 → reg X = 0 → T.dist X ≠ 0 ∧ T.dist X ≤ T.dist o + 1) ∧
    (∀ w ∈ nbr D.es o, reg w ≠ 0 → T.dist (D.n + reg w - 1) ≠ 0 ∧
      T.dist (D.n + reg w - 1) ≤ T.dist o + 1)) ∧
  (∀ j (h : j < D.rg.length), o = D.n + j → ∀ c ∈ D.rg[j], ∀ X, pc c = X + 2 → reg X = 0 →
    T.dist X ≠ 0 ∧ T.dist X ≤ T.dist o + 1)

theorem Done.mono {T T' : Tab} {o : ℕ} (h : Done D reg pc T o) (m : Mono T T')
    (ho : T.dist o ≠ 0) : Done D reg pc T' o := by
  have e : ∀ x, T.dist x ≠ 0 ∧ T.dist x ≤ T.dist o + 1 →
      T'.dist x ≠ 0 ∧ T'.dist x ≤ T'.dist o + 1 := fun x hx => by
    rw [m x hx.1, m o ho]; exact hx
  exact ⟨fun hon => ⟨fun X a b => e _ ((h.1 hon).1 X a b), fun w a b => e _ ((h.1 hon).2 w a b)⟩,
    fun j hj ej c hc X a b => e _ (h.2 j hj ej c hc X a b)⟩

/-- The work of an object. -/
def wt (D : Data) (o : ℕ) : ℕ :=
  if o < D.n then (nbr D.es o).length else (D.rg[o - D.n]?.getD []).length

theorem sum_range_get (l : List (List ℕ)) :
    ∑ j ∈ Finset.range l.length, (l[j]?.getD []).length = (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp [ih, add_comm]

theorem wt_sum (g : Good D reg pc) (l : List ℕ) (hl : l.Nodup)
    (hlt : ∀ o ∈ l, o < D.n + D.rg.length) : (l.map (wt D)).sum ≤ 2 * D.es.length + D.n := by
  rw [← List.sum_toFinset _ hl]
  have : l.toFinset ⊆ Finset.range (D.n + D.rg.length) := fun o ho =>
    Finset.mem_range.2 (hlt o (List.mem_toFinset.1 ho))
  refine le_trans (Finset.sum_le_sum_of_subset this) ?_
  rw [Finset.sum_range_add]
  have a : ∑ x ∈ Finset.range D.n, wt D x ≤ 2 * D.es.length := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun x hx => ?_)))
      (nbr_sum_le D.es (Finset.range D.n))
    rw [wt, if_pos (Finset.mem_range.1 hx)]
  have b : ∑ x ∈ Finset.range D.rg.length, wt D (D.n + x) ≤ D.n := by
    refine le_trans (le_of_eq ?_) g.rgs
    rw [← sum_range_get]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [wt, if_neg (by omega), Nat.add_sub_cancel_left]
  omega

structure MState (D : Data) (reg pc : ℕ → ℕ) (H : ℕ) (σ0 : Regs) (m : ℕ) (T : Tab)
    (ord : List ℕ) (σ : Regs) : Prop where
  q : BQ D reg pc H T ord σ
  done : ∀ i (h : i < ord.length), i < m → Done D reg pc T ord[i]
  level : ∀ (h : m < ord.length), ∀ o ∈ ord, T.dist o ≤ T.dist ord[m] + 1
  term : ∀ w < D.n, ∀ z ∈ nbr D.es w, Term D reg w z →
    T.dist (D.n + reg w - 1) ≠ 0 ∧ T.dist (D.n + reg w - 1) ≤ 2
  fr : SFrame D.n H σ0 σ
  r72 : σ 72 = (m : ℤ)

theorem nbs_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ0 σ : Regs}
    (s : Stat D reg pc H lo free σ0) (fr : SFrame D.n H σ0 σ) {T : Tab} {ord : List ℕ}
    (h : BQ D reg pc H T ord σ) {m c d p : ℕ} (hm : m < ord.length) (hd : d = T.dist ord[m] + 1)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hc : c < D.n) (hcm : ord[m] = c)
    (h74 : σ 74 = (c : ℤ)) (h76 : σ 76 = (d : ℤ)) (h92 : σ 92 = (p : ℤ))
    (hll : LL σ lo free p (nbr D.es c)) :
    Runs V (.whilelt 11 92 nbBody) σ (fun t σ' => t ≤ (nbr D.es c).length * 30 + 1 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ o ∈ ord', T'.dist o ≤ d) ∧
        (∀ w ∈ nbr D.es c, reg w ≠ 0 → T'.dist (D.n + reg w - 1) ≠ 0 ∧
          T'.dist (D.n + reg w - 1) ≤ d)) ∧
      (∀ a, a ≠ 90 → (a < 92 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) → σ' a = σ a)) := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have cc := s.c
  have creg : ∀ x, x < 50 → σ x = σ0 x := fun x hx => fr x (by omega) (by omega)
  have mo : ord[m] ∈ ord := List.getElem_mem hm
  have cmem : c ∈ ord := hcm ▸ mo
  have rc0 : reg c = 0 := (h.snd_node c hc cmem).1
  have two_c : 2 ≤ T.dist c := h.two c cmem
  have dc : d = T.dist c + 1 := by rw [hd, hcm]
  have mlen := h.len g
  have dm := h.dle m hm
  have dlen : d ≤ ord.length + 2 := by omega
  refine r_list (c := 28) (l := nbr D.es c) (p := p) (lo := lo) (free := free)
    (fun done σ' => (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ o ∈ ord', T'.dist o ≤ d) ∧
        (∀ w ∈ done, reg w ≠ 0 → T'.dist (D.n + reg w - 1) ≠ 0 ∧
          T'.dist (D.n + reg w - 1) ≤ d)) ∧
      (∀ a, a ≠ 90 → (a < 92 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) → σ' a = σ a))
    (by omega) ⟨⟨T, ord, h, ⟨[], by simp⟩, Mono.refl T, hmax, by simp⟩, fun _ _ _ _ => rfl⟩ h92
    (by rw [creg 11 (by omega)]; exact cc.r11) hll ?_ (fun k σ' hk hh => ⟨by omega, hh⟩)
  rintro done w rest τ q nx el ⟨⟨T2, ord2, h2, ⟨ext, he⟩, mono2, max2, cl2⟩, f2⟩ r92 q1 q2 qv qn r11
  have wm : w ∈ nbr D.es c := by rw [el]; simp
  have wn : w < D.n := nbr_lt g.eslt wm
  have treg : ∀ a, a < 90 → τ a = σ a := fun a ha => f2 a (by omega) (by omega) (by omega)
  have c0 : ∀ a, a < 50 → τ a = σ0 a := fun a ha => by rw [treg a (by omega), creg a ha]
  have rw_ : τ (H + D.n + w) = (reg w : ℤ) := by
    rw [f2 _ (by omega) (by omega) (by omega), fr _ (by omega) (by omega)]; exact s.reg w wn
  have rwle := g.regle w
  have t74 : τ 74 = (c : ℤ) := by rw [treg 74 (by omega)]; exact h74
  have t76 : τ 76 = (d : ℤ) := by rw [treg 76 (by omega)]; exact h76
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [c0 10 (by omega)]; exact cc.r10
  have qlo : lo ≤ q := q1
  unfold nbBody
  refine r_seq (r_loadN q (w : ℤ) r92 qv ?_)
  refine r_seq (r_addN (H + D.n) w (by simp (disch := omega) only [update_of_ne, c0, cc.r21])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H + D.n + w) (reg w : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, rw_]) ?_)
  set τ1 := update (update (update τ 93 (w : ℤ)) 94 ((H + D.n + w : ℕ) : ℤ)) 94 (reg w : ℤ) with hτ1
  have p1 : ∀ a, a ≠ 93 → a ≠ 94 → τ1 a = τ a := fun a a1 a2 => by
    rw [hτ1, update_of_ne a2, update_of_ne a2, update_of_ne a1]
  have p94 : τ1 94 = (reg w : ℤ) := by rw [hτ1, update_self]
  have p93 : τ1 93 = (w : ℤ) := by
    rw [hτ1, update_of_ne (by omega), update_of_ne (by omega), update_self]
  clear_value τ1
  have p11 : τ1 11 = ((0 : ℕ) : ℤ) := by rw [p1 11 (by omega) (by omega)]; exact r11
  have h2' : BQ D reg pc H T2 ord2 τ1 := h2.frame g
    (fun a a1 a2 => p1 a (by omega) (by omega)) (p1 90 (by omega) (by omega))
  -- the effect of the discovery
  have disc : Runs V (.ifle 94 11 .skip
      (.seq (.add 95 31 13) <| .seq (.add 95 95 94) <| .seq (.sub 95 95 10) <| .seq (.load 96 95) <|
        .ifle 96 11 nbNew .skip)) τ1
      (fun t σ' => t ≤ 20 ∧
        (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord2 ++ ext) ∧ Mono T2 T' ∧
          (∀ o ∈ ord', T'.dist o ≤ d) ∧
          (reg w ≠ 0 → T'.dist (D.n + reg w - 1) ≠ 0 ∧ T'.dist (D.n + reg w - 1) ≤ d)) ∧
        (∀ a, a ≠ 90 → (a < 95 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) →
          σ' a = τ1 a)) := by
    refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
    · rw [p94, p11] at h1
      have w0 : reg w = 0 := by
        have : reg w ≤ 0 := by exact_mod_cast h1
        omega
      exact r_skip ⟨by omega, ⟨T2, ord2, h2', ⟨[], by simp⟩, Mono.refl _, max2,
        fun c0 => absurd w0 c0⟩, fun _ _ _ _ => rfl⟩
    have w0 : reg w ≠ 0 := by
      rw [p94, p11] at h1
      intro e; exact h1 (by simp [e])
    obtain ⟨j, hj⟩ : ∃ j, reg w = j + 1 := ⟨reg w - 1, by omega⟩
    have jl : j < D.rg.length := by omega
    have wmem : w ∈ D.rg[j] := by
      obtain ⟨j', hj', e', hm'⟩ := g.code.to_mem w w0
      have : j' = j := by omega
      subst this; exact hm'
    have idx : D.n + reg w - 1 = D.n + j := by omega
    have hlen2 := h2'.len g
    refine r_seq (r_addN (H + 11 * D.n) D.n
      (by rw [p1 31 (by omega) (by omega), c0 31 (by omega)]; exact cc.r31)
      (by rw [p1 13 (by omega) (by omega), c0 13 (by omega)]; exact cc.r13)
      (by omega) ?_)
    refine r_seq (r_addN (H + 11 * D.n + D.n) (reg w) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, p94]) (by omega) ?_)
    refine r_seq (r_subN (H + 11 * D.n + D.n + reg w) 1 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, p1, c0, cc.r10]) (by omega) (by omega) ?_)
    have eaddr : H + 11 * D.n + D.n + reg w - 1 = H + 11 * D.n + (D.n + j) := by omega
    rw [eaddr]
    have dj : τ1 (H + 11 * D.n + (D.n + j)) = (T2.dist (D.n + j) : ℤ) := h2'.dist _ (by omega)
    refine r_seq (r_loadN (H + 11 * D.n + (D.n + j)) (T2.dist (D.n + j) : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, dj]) ?_)
    set τ2 := update (update (update (update τ1 95 ((H + 11 * D.n + D.n : ℕ) : ℤ)) 95
      ((H + 11 * D.n + D.n + reg w : ℕ) : ℤ)) 95 ((H + 11 * D.n + (D.n + j) : ℕ) : ℤ)) 96
      (T2.dist (D.n + j) : ℤ) with hτ2
    have r1 : ∀ a, a ≠ 95 → a ≠ 96 → τ2 a = τ1 a := fun a a1 a2 => by
      rw [hτ2, update_of_ne a2, update_of_ne a1, update_of_ne a1, update_of_ne a1]
    have r95 : τ2 95 = ((H + 11 * D.n + (D.n + j) : ℕ) : ℤ) := by
      rw [hτ2, update_of_ne (by omega), update_self]
    have r96 : τ2 96 = (T2.dist (D.n + j) : ℤ) := by rw [hτ2, update_self]
    clear_value τ2
    have r11' : τ2 11 = ((0 : ℕ) : ℤ) := by rw [r1 11 (by omega) (by omega)]; exact p11
    refine r_ifle (fun h3 => ?_) (fun h3 => ?_)
    swap
    · have nz : T2.dist (D.n + j) ≠ 0 := by
        rw [r96, r11'] at h3
        intro e0; exact h3 (by simp [e0])
      refine r_skip ⟨by omega, ⟨T2, ord2, h2'.frame g (fun a a1 a2 => r1 a (by omega) (by omega))
        (r1 90 (by omega) (by omega)), ⟨[], by simp⟩, Mono.refl _, max2,
        fun _ => by rw [idx]; exact ⟨nz, max2 _ ((h2.mem _ (by omega)).2 nz)⟩⟩, ?_⟩
      intro a a1 a2 a3
      exact r1 a (by omega) (by omega)
    have z0 : T2.dist (D.n + j) = 0 := by
      rw [r96, r11'] at h3
      have : T2.dist (D.n + j) ≤ 0 := by exact_mod_cast h3
      omega
    have base : ∀ a, a < 90 → τ2 a = τ a := fun a ha => by
      rw [r1 a (by omega) (by omega), p1 a (by omega) (by omega)]
    have s76 : τ2 76 = (d : ℤ) := by rw [base 76 (by omega)]; exact t76
    have s74 : τ2 74 = (c : ℤ) := by rw [base 74 (by omega)]; exact t74
    have s10 : τ2 10 = ((1 : ℕ) : ℤ) := by rw [base 10 (by omega)]; exact t10
    have s13 : τ2 13 = (D.n : ℤ) := by
      rw [base 13 (by omega), c0 13 (by omega)]; exact cc.r13
    have s28 : τ2 28 = ((H + 8 * D.n : ℕ) : ℤ) := by
      rw [base 28 (by omega), c0 28 (by omega)]; exact cc.r28
    have s29 : τ2 29 = ((H + 9 * D.n : ℕ) : ℤ) := by
      rw [base 29 (by omega), c0 29 (by omega)]; exact cc.r29
    have s32 : τ2 32 = ((H + 13 * D.n : ℕ) : ℤ) := by
      rw [base 32 (by omega), c0 32 (by omega)]; exact cc.r32
    have s93 : τ2 93 = (w : ℤ) := by rw [r1 93 (by omega) (by omega)]; exact p93
    have s94 : τ2 94 = (reg w : ℤ) := by rw [r1 94 (by omega) (by omega)]; exact p94
    have s90 : τ2 90 = (ord2.length : ℤ) := by
      rw [r1 90 (by omega) (by omega)]; exact h2'.r90
    have b2 : ord2.length < D.n + D.rg.length := by
      have nm := h2.fresh (o := D.n + j) (by omega) z0
      have := nodup_length_le (l := ord2 ++ [D.n + j]) (n := D.n + D.rg.length)
        (by
          rw [List.nodup_append]
          exact ⟨h2.nodup, by simp, fun x hx y hy e0 => nm (by simp at hy; subst e0 hy; exact hx)⟩)
        (by
          intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact h2.lt x hx
          · omega)
      first
        | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
        | simpa using this
    unfold nbNew
    refine r_seq (r_storeN (H + 11 * D.n + (D.n + j)) (d : ℤ) r95 s76 ?_)
    refine r_seq (r_subN (reg w) 1 (by simp (disch := omega) only [update_of_ne, s94])
      (by simp (disch := omega) only [update_of_ne, s10]) (by omega) (by omega) ?_)
    have ej : reg w - 1 = j := by omega
    rw [ej]
    refine r_seq (r_addN (H + 8 * D.n) j (by simp (disch := omega) only [update_of_ne, s28])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_storeN (H + 8 * D.n + j) (w : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, s93]) ?_)
    refine r_seq (r_addN (H + 9 * D.n) j (by simp (disch := omega) only [update_of_ne, s29])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_storeN (H + 9 * D.n + j) (c : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, s74]) ?_)
    refine r_seq (r_addN D.n j (by simp (disch := omega) only [update_of_ne, s13])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN (H + 13 * D.n) ord2.length (by simp (disch := omega) only [update_of_ne, s32])
      (by simp (disch := omega) only [update_of_ne, s90]) (by omega) ?_)
    refine r_seq (r_storeN (H + 13 * D.n + ord2.length) ((D.n + j : ℕ) : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
    refine r_addN ord2.length 1 (by simp (disch := omega) only [update_of_ne, s90])
      (by simp (disch := omega) only [update_of_ne, s10]) (by omega) ?_
    set τ3 := update (update (update (update (update (update (update (update (update (update τ2
      (H + 11 * D.n + (D.n + j)) (d : ℤ)) 97 (j : ℤ)) 98 ((H + 8 * D.n + j : ℕ) : ℤ))
      (H + 8 * D.n + j) (w : ℤ)) 98 ((H + 9 * D.n + j : ℕ) : ℤ)) (H + 9 * D.n + j) (c : ℤ)) 99
      ((D.n + j : ℕ) : ℤ)) 98 ((H + 13 * D.n + ord2.length : ℕ) : ℤ)) (H + 13 * D.n + ord2.length)
      ((D.n + j : ℕ) : ℤ)) 90 ((ord2.length + 1 : ℕ) : ℤ) with hτ3
    have s90' : τ3 90 = ((ord2.length + 1 : ℕ) : ℤ) := by rw [hτ3, update_self]
    have e3 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → τ3 a =
        update (update (update (update τ1 (H + 11 * D.n + (D.n + j)) (d : ℤ)) (H + 8 * D.n + j)
          (w : ℤ)) (H + 9 * D.n + j) (c : ℤ)) (H + 13 * D.n + ord2.length) ((D.n + j : ℕ) : ℤ) a := by
      intro a a1 a2
      have cong : ∀ (f g : Regs) (x : ℕ) (v : ℤ), (a ≠ x → f a = g a) →
          update f x v a = update g x v a := by
        intro f g x v hh
        by_cases c1 : a = x
        · rw [c1, update_self, update_self]
        · rw [update_of_ne c1, update_of_ne c1]; exact hh c1
      rw [hτ3, update_of_ne (by omega : a ≠ 90)]
      refine cong _ _ _ _ (fun _ => ?_)
      rw [update_of_ne (by omega : a ≠ 98), update_of_ne (by omega : a ≠ 99)]
      refine cong _ _ _ _ (fun _ => ?_)
      rw [update_of_ne (by omega : a ≠ 98)]
      refine cong _ _ _ _ (fun _ => ?_)
      rw [update_of_ne (by omega : a ≠ 98), update_of_ne (by omega : a ≠ 97)]
      refine cong _ _ _ _ (fun _ => ?_)
      exact r1 a (by omega) (by omega)
    have o3 : ∀ a, a ≠ 90 → (a < 95 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) →
        τ3 a = τ1 a := by
      intro a a1 a2 a3
      rw [hτ3]
      repeat rw [update_of_ne (by omega)]
      exact r1 a (by omega) (by omega)
    clear_value τ3
    have cmem2 : c ∈ ord2 := by rw [he]; exact List.mem_append_left _ cmem
    have dc2 : T2.dist c = T.dist c := mono2 c (by omega)
    have push := h2'.pushReg (σ' := τ3) (d := d) (w := w) (z := c) g jl z0 (by omega)
      (by rw [he, List.length_append]; omega) max2 wmem ((nbr_symm _ _ _).1 wm)
      (Or.inr ⟨rc0, cmem2, by omega, by omega⟩) e3 s90'
    refine ⟨by omega, ⟨_, _, push, ⟨[D.n + j], rfl⟩, Mono.upd z0, ?_, ?_⟩, o3⟩
    · intro o ho
      show update T2.dist (D.n + j) d o ≤ d
      rw [update_apply]; split_ifs with e
      · exact le_rfl
      · rw [List.mem_append, List.mem_singleton] at ho
        exact max2 o (ho.resolve_right e)
    · intro _
      rw [idx]
      show update T2.dist (D.n + j) d (D.n + j) ≠ 0 ∧ update T2.dist (D.n + j) d (D.n + j) ≤ d
      rw [update_self]; omega
  refine r_seq (r_mono disc ?_)
  rintro k τ4 ⟨hk, ⟨T4, ord4, h4, ⟨ext4, he4⟩, mono4, max4, cl4⟩, f4⟩
  have u92 : τ4 92 = (q : ℤ) := by
    rw [f4 92 (by omega) (by omega) (by omega), p1 92 (by omega) (by omega)]; exact r92
  have u10 : τ4 10 = ((1 : ℕ) : ℤ) := by
    rw [f4 10 (by omega) (by omega) (by omega), p1 10 (by omega) (by omega)]; exact t10
  have uqn : τ4 (q + 1) = (nx : ℤ) := by
    rw [f4 _ (by omega) (by omega) (by omega), p1 _ (by omega) (by omega)]; exact qn
  have u11 : τ4 11 = ((0 : ℕ) : ℤ) := by
    rw [f4 11 (by omega) (by omega) (by omega)]; exact p11
  refine r_seq (r_addN q 1 u92 u10 (by omega) ?_)
  refine r_loadN (q + 1) (nx : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, uqn]) ?_
  set τ5 := update (update τ4 93 ((q + 1 : ℕ) : ℤ)) 92 (nx : ℤ) with hτ5
  have p5 : ∀ a, a ≠ 92 → a ≠ 93 → τ5 a = τ4 a := fun a a1 a2 => by
    rw [hτ5, update_of_ne a1, update_of_ne a2]
  have v92 : τ5 92 = (nx : ℤ) := by rw [hτ5, update_self]
  clear_value τ5
  refine ⟨by omega, ⟨⟨T4, ord4, h4.frame g (fun a a1 a2 => p5 a (by omega) (by omega))
    (p5 90 (by omega) (by omega)), ⟨ext ++ ext4, by rw [he4, he, List.append_assoc]⟩,
    mono2.trans mono4, max4, ?_⟩, ?_⟩, v92, ?_, ?_⟩
  · intro x hx rx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have a := cl2 x hx rx
      rw [mono4 _ a.1]; exact a
    · exact cl4 rx
  · intro a a1 a2 a3
    rw [p5 a (by omega) (by omega), f4 a a1 (by omega) a3, p1 a (by omega) (by omega)]
    exact f2 a a1 a2 a3
  · rw [p5 11 (by omega) (by omega)]; exact u11
  · intro x x1 x2
    rw [p5 x (by omega) (by omega), f4 x (by omega) (by omega) (by omega),
      p1 x (by omega) (by omega)]

/-- The members of a region: discover their parents. -/
theorem members_up_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ0 σ : Regs}
    (s : Stat D reg pc H lo free σ0) (fr : SFrame D.n H σ0 σ) {T : Tab} {ord : List ℕ}
    (h : BQ D reg pc H T ord σ) {m d j a : ℕ} (hm : m < ord.length) (hd : d = T.dist ord[m] + 1)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hj : j < D.rg.length) (hmj : ord[m] = D.n + j)
    (h76 : σ 76 = (d : ℤ)) (h92 : σ 92 = (a : ℤ)) (h93 : σ 93 = ((D.rg[j]).length : ℤ))
    (h94 : σ 94 = 0) (hS : Seg σ a D.rg[j]) (ha : 100 ≤ a) (haH : a + (D.rg[j]).length ≤ H) :
    Runs V (.whilelt 94 93 regBody) σ (fun t σ' => t ≤ (D.rg[j]).length * 30 + 1 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ o ∈ ord', T'.dist o ≤ d) ∧
        (∀ c ∈ D.rg[j], ∀ X, pc c = X + 2 → reg X = 0 → T'.dist X ≠ 0 ∧ T'.dist X ≤ d)) ∧
      (∀ x, x ≠ 90 → (x < 79 ∨ 80 ≤ x) → (x < 81 ∨ 89 ≤ x) → x ≠ 92 → x ≠ 94 →
        (x < H + 8 * D.n ∨ H + 15 * D.n ≤ x) → σ' x = σ x)) := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have cc := s.c
  have creg : ∀ x, x < 50 → σ x = σ0 x := fun x hx => fr x (by omega) (by omega)
  refine r_count (N := (D.rg[j]).length) (c := 28) (fun i τ =>
    (∃ T' ord', BQ D reg pc H T' ord' τ ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
      (∀ o ∈ ord', T'.dist o ≤ d) ∧
      (∀ c ∈ (D.rg[j]).take i, ∀ X, pc c = X + 2 → reg X = 0 → T'.dist X ≠ 0 ∧ T'.dist X ≤ d)) ∧
    τ 92 = ((a + i : ℕ) : ℤ) ∧
    (∀ x, x ≠ 90 → (x < 79 ∨ 80 ≤ x) → (x < 81 ∨ 89 ≤ x) → x ≠ 92 → x ≠ 94 →
      (x < H + 8 * D.n ∨ H + 15 * D.n ≤ x) → τ x = σ x))
    ⟨⟨T, ord, h, ⟨[], by simp⟩, Mono.refl T, hmax, by simp⟩, by simpa using h92,
      fun _ _ _ _ _ _ _ => rfl⟩ h94 h93 ?_ ?_
  swap
  · rintro k σ' hk ⟨⟨T', ord', a1, a2, a3, a4, a5⟩, _, fr'⟩ _ _
    rw [List.take_length] at a5
    exact ⟨by omega, ⟨T', ord', a1, a2, a3, a4, a5⟩, fr'⟩
  rintro i hi τ ⟨⟨T2, ord2, h2, ⟨ext, he⟩, mono2, max2, cl2⟩, t92, f2⟩ t94 t93
  obtain ⟨c, hc⟩ : ∃ c, (D.rg[j])[i] = c := ⟨_, rfl⟩
  have cmem : c ∈ D.rg[j] := hc ▸ List.getElem_mem hi
  have cn : c < D.n := g.rgl _ (List.getElem_mem hj) c cmem
  have treg : ∀ x, x < 50 → τ x = σ x := fun x hx =>
    f2 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [treg 10 (by omega), creg 10 (by omega)]; exact cc.r10
  have t76 : τ 76 = (d : ℤ) := by
    rw [f2 76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h76
  have cellc : τ (a + i) = (c : ℤ) := by
    rw [f2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hS i hi, hc]
  unfold regBody
  refine r_seq (r_loadN (a + i) (c : ℤ) t92 cellc ?_)
  set τ1 := update τ 79 (c : ℤ) with hτ1
  have p1 : ∀ x, x ≠ 79 → τ1 x = τ x := fun x hx => by rw [hτ1, update_of_ne hx]
  have p79 : τ1 79 = (c : ℤ) := by rw [hτ1, update_self]
  clear_value τ1
  have h2' : BQ D reg pc H T2 ord2 τ1 := h2.frame g (fun x x1 x2 => p1 x (by omega))
    (p1 90 (by omega))
  have fr1 : SFrame D.n H σ0 τ1 := by
    intro x x1 x2
    rw [p1 x (by omega), f2 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact fr x x1 x2
  have hm2 : m < ord2.length := by rw [he, List.length_append]; omega
  have em2 : ord2[m] = ord[m] := by simp only [he]; rw [List.getElem_append_left hm]
  have dm0 : T.dist ord[m] ≠ 0 := by have := h.two _ (List.getElem_mem hm); omega
  have hd2 : d = T2.dist ord2[m] + 1 := by rw [em2, mono2 _ dm0]; exact hd
  have cobj : obj D.n reg c = ord2[m] := by
    rw [em2, hmj, obj, g.code.of_mem j hj c cmem, if_neg (by omega)]
    omega
  refine r_seq (r_mono (upd_spec g L s fr1 h2' hm2 hd2 max2 cn p79
    (by rw [p1 76 (by omega)]; exact t76) cobj) ?_)
  rintro k τ2 ⟨hk, ⟨T3, ord3, h3, ⟨ext3, he3⟩, mono3, max3, cl3⟩, f3⟩
  have low : ∀ x, x ≠ 90 → x < 81 → τ2 x = τ1 x := fun x x1 x2 => f3 x x1 (by omega) (by omega)
  have u92 : τ2 92 = ((a + i : ℕ) : ℤ) := by
    rw [f3 92 (by omega) (by omega) (by omega), p1 92 (by omega)]; exact t92
  have u94 : τ2 94 = (i : ℤ) := by
    rw [f3 94 (by omega) (by omega) (by omega), p1 94 (by omega)]; exact t94
  have u93 : τ2 93 = ((D.rg[j]).length : ℤ) := by
    rw [f3 93 (by omega) (by omega) (by omega), p1 93 (by omega)]; exact t93
  have u10 : τ2 10 = ((1 : ℕ) : ℤ) := by
    rw [low 10 (by omega) (by omega), p1 10 (by omega)]; exact t10
  refine r_seq (r_addN (a + i) 1 u92 u10 (by omega) ?_)
  refine r_addN i 1 (by simp (disch := omega) only [update_of_ne, u94])
    (by simp (disch := omega) only [update_of_ne, u10]) (by omega) ?_
  set τ3 := update (update τ2 92 ((a + i + 1 : ℕ) : ℤ)) 94 ((i + 1 : ℕ) : ℤ) with hτ3
  have p3 : ∀ x, x ≠ 92 → x ≠ 94 → τ3 x = τ2 x := fun x x1 x2 => by
    rw [hτ3, update_of_ne x2, update_of_ne x1]
  have v92 : τ3 92 = ((a + (i + 1) : ℕ) : ℤ) := by
    rw [hτ3, update_of_ne (by omega), update_self]; congr 1
  have v94 : τ3 94 = ((i + 1 : ℕ) : ℤ) := by rw [hτ3, update_self]
  clear_value τ3
  refine ⟨by omega, ⟨⟨T3, ord3, h3.frame g (fun x x1 x2 => p3 x (by omega) (by omega))
    (p3 90 (by omega) (by omega)), ⟨ext ++ ext3, by rw [he3, he, List.append_assoc]⟩,
    mono2.trans mono3, max3, ?_⟩, v92, ?_⟩, v94, by rw [p3 93 (by omega) (by omega)]; exact u93⟩
  · intro c' hc' X hX rX
    rw [List.take_succ_eq_append_getElem hi, hc, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · have a' := cl2 c' hc' X hX rX
      rw [mono3 _ a'.1]; exact a'
    · exact cl3 X hX rX
  · intro x x1 x2 x3 x4 x5 x6
    rw [p3 x x4 x5, f3 x x1 x3 x6, p1 x (by omega)]
    exact f2 x x1 x2 x3 x4 x5 x6

theorem node_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ0 τ : Regs}
    (s : Stat D reg pc H lo free σ0) {m : ℕ} {T : Tab} {ord : List ℕ}
    (h : MState D reg pc H σ0 m T ord τ) (hm : m < ord.length) :
    Runs V mainNode τ (fun t σ' => t ≤ 40 * wt D ord[m] + 80 ∧
      (∃ T' ord', MState D reg pc H σ0 (m + 1) T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext))) := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have cc := s.c
  have creg : ∀ x, x < 50 → τ x = σ0 x := fun x hx => h.fr x (by omega) (by omega)
  have mo : ord[m] ∈ ord := List.getElem_mem hm
  have mlen := h.q.len g
  have dm := h.q.dle m hm
  have two_m : 2 ≤ T.dist ord[m] := h.q.two _ mo
  obtain ⟨o, ho⟩ : ∃ o, ord[m] = o := ⟨_, rfl⟩
  have olt : o < D.n + D.rg.length := h.q.lt _ (ho ▸ mo)
  obtain ⟨d, hd⟩ : ∃ d, d = T.dist o + 1 := ⟨_, rfl⟩
  have hmax : ∀ x ∈ ord, T.dist x ≤ d := fun x hx => by
    have := h.level hm x hx; rw [ho] at this; omega
  have qm : τ (H + 13 * D.n + m) = (o : ℤ) := by rw [h.q.q m hm, ho]
  have dist_o : τ (H + 11 * D.n + o) = (T.dist o : ℤ) := h.q.dist o olt
  have hdo : T.dist o ≤ m + 2 := ho ▸ dm
  unfold mainNode
  refine r_seq (r_addN (H + 13 * D.n) m (by rw [creg 32 (by omega)]; exact cc.r32) h.r72
    (by omega) ?_)
  refine r_seq (r_loadN (H + 13 * D.n + m) (o : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, qm]) ?_)
  refine r_seq (r_addN (H + 11 * D.n) o
    (by simp (disch := omega) only [update_of_ne, creg, cc.r31])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H + 11 * D.n + o) (T.dist o : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, dist_o]) ?_)
  refine r_seq (r_addN (T.dist o) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, creg, cc.r10]) (by omega) ?_)
  rw [← hd]
  set τ1 := update (update (update (update (update τ 73 ((H + 13 * D.n + m : ℕ) : ℤ)) 74 (o : ℤ))
    75 ((H + 11 * D.n + o : ℕ) : ℤ)) 76 (T.dist o : ℤ)) 76 (d : ℤ) with hτ1
  have p1 : ∀ x, (x < 73 ∨ 77 ≤ x) → τ1 x = τ x := fun x hx => by
    rw [hτ1, update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega), update_of_ne (by omega)]
  have p74 : τ1 74 = (o : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p76 : τ1 76 = (d : ℤ) := by rw [hτ1, update_self]
  clear_value τ1
  have h1 : BQ D reg pc H T ord τ1 := h.q.frame g (fun x x1 x2 => p1 x (by omega)) (p1 90 (by omega))
  have fr1 : SFrame D.n H σ0 τ1 := fun x x1 x2 => by rw [p1 x (by omega)]; exact h.fr x x1 x2
  have hd' : d = T.dist ord[m] + 1 := by rw [ho]; exact hd
  -- the case analysis
  have cas : Runs V (.ifle 13 74 regCase nodeCase) τ1 (fun t σ' => t ≤ 40 * wt D o + 60 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ x ∈ ord', T'.dist x ≤ d) ∧ Done D reg pc T' o) ∧
      (∀ x, x ≠ 90 → (x < 77 ∨ 100 ≤ x) → (x < H + 8 * D.n ∨ H + 15 * D.n ≤ x) →
        σ' x = τ1 x)) := by
    have p13 : τ1 13 = (D.n : ℤ) := by
      rw [p1 13 (by omega), creg 13 (by omega)]; exact cc.r13
    refine r_ifle (fun hc => ?_) (fun hc => ?_)
    · rw [p13, p74] at hc
      have no : D.n ≤ o := by exact_mod_cast hc
      obtain ⟨j, hj⟩ : ∃ j, o = D.n + j := ⟨o - D.n, by omega⟩
      have jl : j < D.rg.length := by omega
      obtain ⟨a, ha, haS, a100, aH⟩ := s.rs j jl
      have wto : wt D o = (D.rg[j]).length := by
        rw [wt, if_neg (by omega), show o - D.n = j by omega, List.getElem?_eq_getElem jl]
        rfl
      have rsj : τ1 (H + 5 * D.n + j) = (a : ℤ) := by
        rw [p1 _ (by omega), h.fr _ (by omega) (by omega)]; exact ha
      have segτ : ∀ x, a ≤ x → x < a + (D.rg[j]).length + 1 → τ1 x = σ0 x := fun x x1 x2 => by
        rw [p1 x (by omega)]; exact h.fr x (by omega) (by omega)
      have lencell : τ1 a = ((D.rg[j]).length : ℤ) := by
        rw [segτ a le_rfl (by omega)]
        exact haS 0 (Nat.succ_pos _)
      have p10 : τ1 10 = ((1 : ℕ) : ℤ) := by
        rw [p1 10 (by omega), creg 10 (by omega)]; exact cc.r10
      unfold regCase
      refine r_seq (r_subN o D.n p74 p13 no (by omega) ?_)
      have ej : o - D.n = j := by omega
      rw [ej]
      refine r_seq (r_addN (H + 5 * D.n) j
        (by simp (disch := omega) only [update_of_ne, p1, creg, cc.r25])
        (by simp (disch := omega) only [update_self]) (by omega) ?_)
      refine r_seq (r_loadN (H + 5 * D.n + j) (a : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, rsj]) ?_)
      refine r_seq (r_loadN a ((D.rg[j]).length : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, lencell]) ?_)
      refine r_seq (r_addN a 1 (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_of_ne, p10]) (by omega) ?_)
      refine r_seq (r_constN 0 (by omega) ?_)
      set τ2 := update (update (update (update (update (update τ1 91 (j : ℤ)) 92
        ((H + 5 * D.n + j : ℕ) : ℤ)) 92 (a : ℤ)) 93 ((D.rg[j]).length : ℤ)) 92 ((a + 1 : ℕ) : ℤ)) 94
        ((0 : ℕ) : ℤ) with hτ2
      have p2 : ∀ x, (x < 91 ∨ 95 ≤ x) → τ2 x = τ1 x := fun x hx => by
        rw [hτ2, update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
          update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
      have q92 : τ2 92 = ((a + 1 : ℕ) : ℤ) := by
        rw [hτ2]; simp (disch := omega) only [update_of_ne, update_self]
      have q93 : τ2 93 = ((D.rg[j]).length : ℤ) := by
        rw [hτ2]; simp (disch := omega) only [update_of_ne, update_self]
      have q94 : τ2 94 = 0 := by rw [hτ2, update_self]; rfl
      clear_value τ2
      have h2 : BQ D reg pc H T ord τ2 := h1.frame g (fun x x1 x2 => p2 x (by omega))
        (p2 90 (by omega))
      have fr2 : SFrame D.n H σ0 τ2 := fun x x1 x2 => by rw [p2 x (by omega)]; exact fr1 x x1 x2
      have S2 : Seg τ2 (a + 1) D.rg[j] := by
        intro i hi
        rw [p2 _ (by omega), segτ _ (by omega) (by omega)]
        have := haS (i + 1) (by simpa using hi)
        rw [Nat.add_assoc, Nat.add_comm 1 i]
        first
          | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
          | simpa using this
      refine r_mono (members_up_spec g L s fr2 h2 hm hd' hmax jl (by omega)
        (by rw [p2 76 (by omega)]; exact p76) q92 q93 q94 S2 (by omega) (by omega)) ?_
      rintro k σ' ⟨hk, ⟨T', ord', a1, a2, a3, a4, a5⟩, f'⟩
      refine ⟨by omega, ⟨T', ord', a1, a2, a3, a4, ?_⟩, ?_⟩
      · refine ⟨fun c => absurd c (by omega), fun j' hj' e c hc X hX rX => ?_⟩
        have : j' = j := by omega
        subst this
        have r := a5 c hc X hX rX
        have : T'.dist o = T.dist o := a3 o (by rw [← ho]; omega)
        rw [this, ← hd]; exact r
      · intro x x1 x2 x3
        rw [f' x x1 (by omega) (by omega) (by omega) (by omega) x3]
        exact p2 x (by omega)
    · rw [p13, p74] at hc
      have no : o < D.n := by
        have : ¬ D.n ≤ o := fun c => hc (by exact_mod_cast c)
        omega
      have oc : o ∈ ord := ho ▸ mo
      have ro : reg o = 0 := (h.q.snd_node o no oc).1
      have wto : wt D o = (nbr D.es o).length := by rw [wt, if_pos no]
      have cobj : obj D.n reg o = ord[m] := by rw [obj, if_pos ro, ho]
      unfold nodeCase
      refine r_seq (r_copy ?_)
      rw [p74]
      set τ2 := update τ1 79 (o : ℤ) with hτ2
      have p2 : ∀ x, x ≠ 79 → τ2 x = τ1 x := fun x hx => by rw [hτ2, update_of_ne hx]
      have q79 : τ2 79 = (o : ℤ) := by rw [hτ2, update_self]
      clear_value τ2
      have h2 : BQ D reg pc H T ord τ2 := h1.frame g (fun x x1 x2 => p2 x (by omega))
        (p2 90 (by omega))
      have fr2 : SFrame D.n H σ0 τ2 := fun x x1 x2 => by rw [p2 x (by omega)]; exact fr1 x x1 x2
      refine r_seq (r_mono (upd_spec g L s fr2 h2 hm hd' hmax no q79
        (by rw [p2 76 (by omega)]; exact p76) cobj) ?_)
      rintro k τ3 ⟨hk, ⟨T3, ord3, h3, ⟨ext3, he3⟩, mono3, max3, cl3⟩, f3⟩
      have fr3 : SFrame D.n H σ0 τ3 := fun x x1 x2 => by
        rw [f3 x (by omega) (by omega) (by omega)]; exact fr2 x x1 x2
      have low : ∀ x, x ≠ 90 → x < 81 → τ3 x = τ2 x := fun x x1 x2 => f3 x x1 (by omega) (by omega)
      have t26 : τ3 26 = ((H + 6 * D.n : ℕ) : ℤ) := by
        rw [fr3 26 (by omega) (by omega)]; exact cc.r26
      have t74 : τ3 74 = (o : ℤ) := by
        rw [low 74 (by omega) (by omega), p2 74 (by omega)]; exact p74
      have t76 : τ3 76 = (d : ℤ) := by
        rw [low 76 (by omega) (by omega), p2 76 (by omega)]; exact p76
      have lists3 : Lists τ3 (H + 6 * D.n) D.n lo free (nbr D.es) :=
        s.lists.frame (fun x x1 x2 => fr3 x (by omega) (by omega))
          (fun x x1 x2 => fr3 x (by omega) (by omega))
      obtain ⟨p, hp, hll⟩ := lists3 o no
      refine r_seq (r_addN (H + 6 * D.n) o t26 t74 (by omega) ?_)
      refine r_seq (r_loadN (H + 6 * D.n + o) (p : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, hp]) ?_)
      set τ4 := update (update τ3 91 ((H + 6 * D.n + o : ℕ) : ℤ)) 92 (p : ℤ) with hτ4
      have p4 : ∀ x, x ≠ 91 → x ≠ 92 → τ4 x = τ3 x := fun x x1 x2 => by
        rw [hτ4, update_of_ne x2, update_of_ne x1]
      have q92 : τ4 92 = (p : ℤ) := by rw [hτ4, update_self]
      clear_value τ4
      have h4 : BQ D reg pc H T3 ord3 τ4 := h3.frame g (fun x x1 x2 => p4 x (by omega) (by omega))
        (p4 90 (by omega) (by omega))
      have fr4 : SFrame D.n H σ0 τ4 := fun x x1 x2 => by
        rw [p4 x (by omega) (by omega)]; exact fr3 x x1 x2
      have hm3 : m < ord3.length := by rw [he3, List.length_append]; omega
      have em3 : ord3[m] = o := by simp only [he3]; rw [List.getElem_append_left hm, ho]
      have do3 : T3.dist o = T.dist o := mono3 o (by rw [← ho]; omega)
      have hll4 : LL τ4 lo free p (nbr D.es o) :=
        hll.mono le_rfl (fun x x1 x2 => p4 x (by omega) (by omega))
      refine r_mono (nbs_spec (c := o) (d := d) (p := p) g L s fr4 h4 hm3 (by rw [em3, do3]; exact hd)
        max3 no em3 (by rw [p4 74 (by omega) (by omega)]; exact t74)
        (by rw [p4 76 (by omega) (by omega)]; exact t76) q92 hll4) ?_
      rintro k' σ' ⟨hk', ⟨T', ord', a1, ⟨ext', he'⟩, a3, a4, a5⟩, f'⟩
      refine ⟨by omega, ⟨T', ord', a1, ⟨ext3 ++ ext', by rw [he', he3, List.append_assoc]⟩,
        mono3.trans a3, a4, ?_⟩, ?_⟩
      · have do' : T'.dist o = T.dist o := (mono3.trans a3) o (by rw [← ho]; omega)
        refine ⟨fun _ => ⟨fun X hX rX => ?_, fun w hw rw' => ?_⟩, fun j hj e => by omega⟩
        · have r := cl3 X hX rX
          rw [a3 _ r.1, do', ← hd]; exact r
        · rw [do', ← hd]; exact a5 w hw rw'
      · intro x x1 x2 x3
        rw [f' x x1 (by omega) x3, p4 x (by omega) (by omega), f3 x x1 (by omega) x3]
        exact p2 x (by omega)
  refine r_seq (r_mono cas ?_)
  rintro k τ5 ⟨hk, ⟨T5, ord5, h5, ⟨ext, he⟩, mono5, max5, done5⟩, f5⟩
  have u72 : τ5 72 = (m : ℤ) := by
    rw [f5 72 (by omega) (by omega) (by omega), p1 72 (by omega)]; exact h.r72
  have u10 : τ5 10 = ((1 : ℕ) : ℤ) := by
    rw [f5 10 (by omega) (by omega) (by omega), p1 10 (by omega), creg 10 (by omega)]; exact cc.r10
  refine r_addN m 1 u72 u10 (by omega) ?_
  have fin : ∀ x, x ≠ 72 → update τ5 72 ((m + 1 : ℕ) : ℤ) x = τ5 x := fun x hx => update_of_ne hx _ _
  have old : ∀ x ∈ ord, T5.dist x = T.dist x := fun x hx =>
    mono5 x (by have := h.q.two x hx; omega)
  have pref : ∀ i (hi : i < ord.length), ∀ (hi' : i < ord5.length), ord5[i] = ord[i] := by
    intro i hi hi'
    simp only [he]; rw [List.getElem_append_left hi]
  have wte : wt D ord[m] = wt D o := by rw [ho]
  refine ⟨by omega, T5, ord5, ⟨h5.frame g (fun x x1 x2 => fin x (by omega)) (fin 90 (by omega)),
    ?_, ?_, ?_, ?_, by rw [update_self]⟩, ext, he⟩
  · intro i hi him
    have hio : i < ord.length := by omega
    rw [pref i hio hi]
    by_cases c : i < m
    · exact (h.done i hio c).mono mono5 (by have := h.q.two _ (List.getElem_mem hio); omega)
    · have : i = m := by omega
      subst this
      rw [ho]; exact done5
  · intro hm1 x hx
    have a := max5 x hx
    have hm5 : m < ord5.length := by omega
    have srt : T5.dist ord5[m] ≤ T5.dist ord5[m + 1] :=
      List.pairwise_iff_getElem.1 h5.sorted m (m + 1) hm5 hm1 (by omega)
    rw [pref m hm hm5, old _ mo, ho] at srt
    omega
  · intro w hw z hz ht
    have a := h.term w hw z hz ht
    rw [mono5 _ a.1]; exact a
  · intro x x1 x2
    rw [fin x (by omega), f5 x (by omega) (by omega) x2, p1 x (by omega)]
    exact h.fr x x1 x2

theorem _root_.MinDegST.Chains.chk_mainBfs_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ : Regs}
    (s : Stat D reg pc H lo free σ) {T : Tab} {ord : List ℕ} (h : BQ D reg pc H T ord σ)
    (two : Two D T ord)
    (cl : ∀ w < D.n, ∀ z ∈ nbr D.es w, Term D reg w z → T.dist (D.n + reg w - 1) ≠ 0) :
    Runs V mainBfs σ (fun t σ' => t ≤ 230 * D.n + 80 * D.es.length + 10 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ Cert D reg pc T' ord') ∧
      SFrame D.n H σ σ') := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  unfold mainBfs
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update σ 72 ((0 : ℕ) : ℤ) with hσ1
  have p1 : ∀ x, x ≠ 72 → σ1 x = σ x := fun x hx => update_of_ne hx _ _
  have m0 : MState D reg pc H σ 0 T ord σ1 := by
    refine ⟨h.frame g (fun x x1 x2 => p1 x (by omega)) (p1 90 (by omega)),
      fun _ _ c => absurd c (Nat.not_lt_zero _), ?_, ?_,
      fun x x1 x2 => p1 x (by omega), by rw [hσ1, update_self]⟩
    · intro hm x hx
      rw [two.1 x hx, two.1 _ (List.getElem_mem hm)]; omega
    · intro w hw z hz ht
      have a := cl w hw z hz ht
      have lt : D.n + reg w - 1 < D.n + D.rg.length := by
        have := g.regle w
        have : reg w ≠ 0 := ht.1
        omega
      exact ⟨a, by rw [two.1 _ ((h.mem _ lt).2 a)]⟩
  refine r_whileP (fun P τ => ∃ m T' ord', MState D reg pc H σ m T' ord' τ ∧ m ≤ ord'.length ∧
      P = 90 * (D.n + D.rg.length - m) +
        40 * (2 * D.es.length + D.n - ((ord'.take m).map (wt D)).sum))
    (90 * (D.n + D.rg.length) + 40 * (2 * D.es.length + D.n))
    ⟨0, T, ord, m0, Nat.zero_le _, by simp⟩ ?_ ?_
  · rintro P τ ⟨m, T', ord', hs, hml, rfl⟩ hlt
    have hm : m < ord'.length := by
      rw [hs.r72, hs.q.r90] at hlt; exact_mod_cast hlt
    have hlen := hs.q.len g
    refine r_mono (node_spec g L s hs hm) ?_
    rintro t σ' ⟨ht, T2, ord2, hs2, ext, he⟩
    have hm2 : m + 1 ≤ ord2.length := by rw [he, List.length_append]; omega
    have etake : ord2.take (m + 1) = ord'.take m ++ [ord'[m]] := by
      rw [he, List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem hm]
    have hsum := wt_sum g (ord2.take (m + 1)) (hs2.q.nodup.sublist (List.take_sublist _ _))
      (fun o ho => hs2.q.lt o (List.mem_of_mem_take ho))
    rw [etake, List.map_append, List.sum_append] at hsum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    refine ⟨_, ⟨m + 1, T2, ord2, hs2, hm2, rfl⟩, ?_⟩
    rw [etake, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · rintro k P τ ⟨m, T', ord', hs, hml, rfl⟩ hnlt hk
    have em : m = ord'.length := by
      rw [hs.r72, hs.q.r90] at hnlt
      have : ¬ m < ord'.length := by exact_mod_cast hnlt
      omega
    have all : ∀ o ∈ ord', Done D reg pc T' o := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
      exact hs.done i hi (by omega)
    have b := hs.q
    have memo : ∀ o < D.n + D.rg.length, T'.dist o ≠ 0 → o ∈ ord' := fun o ho hd =>
      (b.mem o ho).2 hd
    refine ⟨by omega, ⟨T', ord', b, ?_⟩, hs.fr⟩
    refine ⟨b.nodup, b.lt, b.mem, b.sorted, fun o ho => b.dist_le g ho, b.two, b.snd_reg,
      b.snd_node, hs.term, ?_, ?_⟩
    · intro c hc X hX hpc rX hd
      by_cases rc : reg c = 0
      · have ec : obj D.n reg c = c := by rw [obj, if_pos rc]
        rw [ec] at hd ⊢
        exact (((all c (memo c (by omega) hd)).1 hc).1 X hpc rX)
      · have ec : obj D.n reg c = D.n + reg c - 1 := by rw [obj, if_neg rc]
        obtain ⟨j, hj, e, hmem⟩ := g.code.to_mem c rc
        have ej : D.n + reg c - 1 = D.n + j := by omega
        rw [ec, ej] at hd ⊢
        exact (all _ (memo _ (by omega) hd)).2 j hj rfl c hmem X hpc rX
    · intro c hc rc hd w hw rw'
      exact (((all c (memo c (by omega) hd)).1 hc).2 w hw rw')

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_mainBfs_spec := @MinDegST.Chains.chk_mainBfs_spec
