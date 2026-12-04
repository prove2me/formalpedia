-- Prove2me | solution 1 for MinDegST.Chains.parBfs_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:29:50.502934+00:00
-- url     : https://prove2.me/submissions/15d8886e-483d-4f36-adab-36964c47dfb8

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

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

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

theorem nbr_sum_list (es : List (ℕ × ℕ)) (l : List ℕ) (h : l.Nodup) :
    (l.map fun v => (nbr es v).length).sum ≤ 2 * es.length := by
  rw [← List.sum_toFinset _ h]
  exact nbr_sum_le es _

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

theorem PQ.frame {n H : ℕ} {fs ms pc po} {σ σ' : Regs} (h : PQ n H fs ms pc po σ)
    (e1 : ∀ a, H + 2 * n ≤ a → a < H + 4 * n → σ' a = σ a) (e2 : σ' 70 = σ 70) :
    PQ n H fs ms pc po σ' := by
  have hlen := nodup_length_le h.nodup h.lt
  exact ⟨h.nodup, h.lt, h.mem, h.le, h.src, h.other,
    h.par.frame (fun a h1 h2 => e1 a h1 (by omega)),
    fun i hi => by rw [e1 _ (by omega) (by omega)]; exact h.q i hi, by rw [e2]; exact h.r70⟩

theorem PQ.add {n H : ℕ} {fs ms pc po} {σ σ' : Regs} (h : PQ n H fs ms pc po σ) {j w : ℕ}
    (hj : j < po.length) (hw : w < n) (hnb : w ∈ nbr fs po[j]) (hne : w + 2 ≠ pc po[j])
    (h0 : pc w = 0) (hH : 100 ≤ H)
    (e : ∀ a, H + 2 * n ≤ a → a < H + 4 * n → σ' a =
      update (update σ (H + 2 * n + w) ((po[j] + 2 : ℕ) : ℤ)) (H + 3 * n + po.length) (w : ℤ) a)
    (e2 : σ' 70 = ((po.length + 1 : ℕ) : ℤ)) :
    PQ n H fs ms (update pc w (po[j] + 2)) (po ++ [w]) σ' := by
  have wn : w ∉ po := fun hm => (h.mem w hw).1 hm h0
  have nd : (po ++ [w]).Nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb e => wn (by simp at hb; subst e hb; exact ha)⟩
  have lt : ∀ v ∈ po ++ [w], v < n := by
    intro v hv
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact h.lt v hv
    · exact hw
  have hlen := nodup_length_le nd lt
  rw [List.length_append, List.length_singleton] at hlen
  have hpj : po[j] < n := h.lt _ (List.getElem_mem hj)
  have old : ∀ v ∈ po, update pc w (po[j] + 2) v = pc v := fun v hv =>
    update_of_ne (fun e => wn (by rw [← e]; exact hv)) _ _
  refine ⟨nd, lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [List.mem_append, List.mem_singleton, update_apply]
    split_ifs with e'
    · simp [e']
    · rw [h.mem v hv]; simp [e']
  · intro v
    rw [update_apply]; split
    · omega
    · exact h.le v
  · intro m hm
    exact ⟨List.mem_append_left _ (h.src m hm).1, by rw [old _ (h.src m hm).1]; exact (h.src m hm).2⟩
  · intro i hi hsrc
    by_cases c : i < po.length
    · rw [List.getElem_append_left c] at hsrc
      obtain ⟨j', hj', a, b, d, f⟩ := h.other i c hsrc
      refine ⟨j', by rw [List.length_append]; omega, a, ?_⟩
      rw [List.getElem_append_left c, List.getElem_append_left hj', old _ (List.getElem_mem hj'),
        old _ (List.getElem_mem c)]
      exact ⟨b, d, f⟩
    · have ei : i = po.length := by
        rw [List.length_append, List.length_singleton] at hi; omega
      subst ei
      refine ⟨j, by rw [List.length_append]; omega, hj, ?_⟩
      rw [List.getElem_append_right le_rfl, List.getElem_append_left hj,
        old _ (List.getElem_mem hj)]
      simp only [Nat.sub_self, List.getElem_cons_zero, update_self]
      exact ⟨hnb, hne, trivial⟩
  · intro v hv
    rw [e _ (by omega) (by omega), update_of_ne (by omega)]
    exact h.par.update w (po[j] + 2) v hv
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [e _ (by omega) (by omega)]
    by_cases c : i < po.length
    · rw [List.getElem_append_left c, update_of_ne (by omega), update_of_ne (by omega)]
      exact h.q i c
    · have ei : i = po.length := by omega
      subst ei
      rw [update_self, List.getElem_append_right le_rfl]
      simp
  · rw [e2, List.length_append, List.length_singleton]

theorem parNb_spec {V n H : ℕ} {fs ms} {pc : ℕ → ℕ} {po : List ℕ} {τ : Regs} {j w q nx : ℕ}
    (h : PQ n H fs ms pc po τ) (hj : j < po.length) (hw : w < n) (hnb : w ∈ nbr fs po[j])
    (h10 : τ 10 = ((1 : ℕ) : ℤ)) (h11 : τ 11 = ((0 : ℕ) : ℤ)) (h12 : τ 12 = ((2 : ℕ) : ℤ))
    (h22 : τ 22 = ((H + 2 * n : ℕ) : ℤ)) (h23 : τ 23 = ((H + 3 * n : ℕ) : ℤ))
    (h74 : τ 74 = (po[j] : ℤ)) (h76 : τ 76 = (pc po[j] : ℤ)) (h78 : τ 78 = (q : ℤ))
    (hq : τ q = (w : ℤ)) (hqn : τ (q + 1) = (nx : ℤ)) (hq1 : H + 4 * n ≤ q)
    (hH : 100 ≤ H) (hV : H + 6 * n + q + 10 ≤ V) :
    Runs V parNb τ (fun t σ' => t ≤ 20 ∧
      (∃ pc' po', PQ n H fs ms pc' po' σ' ∧ (∃ ext, po' = po ++ ext) ∧
        (∀ v, pc v ≠ 0 → pc' v = pc v) ∧ (w + 2 ≠ pc po[j] → pc' w ≠ 0)) ∧
      σ' 78 = (nx : ℤ) ∧
      (∀ a, a ≠ 70 → (a < 79 ∨ 86 ≤ a ∨ a = 78) → a ≠ 78 → (a < H + 2 * n ∨ H + 4 * n ≤ a) →
        σ' a = τ a)) := by
  have hlen := nodup_length_le h.nodup h.lt
  have hpj : po[j] < n := h.lt _ (List.getElem_mem hj)
  unfold parNb
  refine r_seq (r_loadN q (w : ℤ) h78 hq ?_)
  refine r_seq (r_addN w 2 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h12]) (by omega) ?_)
  set τ1 := update (update τ 79 (w : ℤ)) 80 ((w + 2 : ℕ) : ℤ) with hτ1
  have p1 : ∀ a, a ≠ 79 → a ≠ 80 → τ1 a = τ a := fun a a1 a2 => by
    rw [hτ1, update_of_ne a2, update_of_ne a1]
  have p79 : τ1 79 = (w : ℤ) := by rw [hτ1, update_of_ne (by omega), update_self]
  have p80 : τ1 80 = ((w + 2 : ℕ) : ℤ) := by rw [hτ1, update_self]
  clear_value τ1
  -- the visit
  have visit : ∀ τ2 : Regs, (∀ a, τ2 a = τ1 a) → w + 2 ≠ pc po[j] →
      Runs V parVisit τ2 (fun t σ' => t ≤ 10 ∧
        (∃ pc' po', PQ n H fs ms pc' po' σ' ∧ (∃ ext, po' = po ++ ext) ∧
          (∀ v, pc v ≠ 0 → pc' v = pc v) ∧ pc' w ≠ 0) ∧
        (∀ a, a ≠ 70 → (a < 81 ∨ 86 ≤ a) → (a < H + 2 * n ∨ H + 4 * n ≤ a) → σ' a = τ1 a)) := by
    intro τ2 e2 hne
    have : τ2 = τ1 := funext e2
    subst this
    unfold parVisit
    refine r_seq (r_addN (H + 2 * n) w (by rw [p1 22 (by omega) (by omega)]; exact h22) p79
      (by omega) ?_)
    have cw : τ2 (H + 2 * n + w) = (pc w : ℤ) := by
      rw [p1 _ (by omega) (by omega)]; exact h.par w hw
    refine r_seq (r_loadN (H + 2 * n + w) (pc w : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, cw]) ?_)
    set τ3 := update (update τ2 81 ((H + 2 * n + w : ℕ) : ℤ)) 82 (pc w : ℤ) with hτ3
    have p3 : ∀ a, a ≠ 81 → a ≠ 82 → τ3 a = τ2 a := fun a a1 a2 => by
      rw [hτ3, update_of_ne a2, update_of_ne a1]
    have p81 : τ3 81 = ((H + 2 * n + w : ℕ) : ℤ) := by rw [hτ3, update_of_ne (by omega), update_self]
    have p82 : τ3 82 = (pc w : ℤ) := by rw [hτ3, update_self]
    clear_value τ3
    refine r_ifle (fun hle => ?_) (fun hle => ?_)
    · have w0 : pc w = 0 := by
        rw [p82, p3 11 (by omega) (by omega), p1 11 (by omega) (by omega), h11] at hle
        have : pc w ≤ 0 := by exact_mod_cast hle
        omega
      refine r_seq (r_addN po[j] 2
        (by rw [p3 74 (by omega) (by omega), p1 74 (by omega) (by omega)]; exact h74)
        (by rw [p3 12 (by omega) (by omega), p1 12 (by omega) (by omega)]; exact h12)
        (by omega) ?_)
      refine r_seq (r_storeN (H + 2 * n + w) ((po[j] + 2 : ℕ) : ℤ)
        (by simp (disch := omega) only [update_of_ne, p81])
        (by simp (disch := omega) only [update_self]) ?_)
      refine r_seq (r_addN (H + 3 * n) po.length
        (by simp (disch := omega) only [update_of_ne, p3, p1, h23])
        (by simp (disch := omega) only [update_of_ne, p3, p1, h.r70]) (by omega) ?_)
      refine r_seq (r_storeN (H + 3 * n + po.length) (w : ℤ)
        (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, p3, p79]) ?_)
      refine r_addN po.length 1
        (by simp (disch := omega) only [update_of_ne, p3, p1, h.r70])
        (by simp (disch := omega) only [update_of_ne, p3, p1, h10]) (by omega) ?_
      set τ4 := update (update (update (update (update τ3 83 ((po[j] + 2 : ℕ) : ℤ))
        (H + 2 * n + w) ((po[j] + 2 : ℕ) : ℤ)) 84 ((H + 3 * n + po.length : ℕ) : ℤ))
        (H + 3 * n + po.length) (w : ℤ)) 70 ((po.length + 1 : ℕ) : ℤ) with hτ4
      have p70 : τ4 70 = ((po.length + 1 : ℕ) : ℤ) := by rw [hτ4, update_self]
      have e4 : ∀ a, H + 2 * n ≤ a → a < H + 4 * n → τ4 a =
          update (update τ (H + 2 * n + w) ((po[j] + 2 : ℕ) : ℤ)) (H + 3 * n + po.length) (w : ℤ) a := by
        intro a a1 a2
        rw [hτ4, update_of_ne (by omega)]
        by_cases c1 : a = H + 3 * n + po.length
        · rw [c1, update_self, update_self]
        · rw [update_of_ne c1, update_of_ne (by omega), update_of_ne c1]
          by_cases c2 : a = H + 2 * n + w
          · rw [c2, update_self, update_self]
          · rw [update_of_ne c2, update_of_ne (by omega), update_of_ne c2, p3 a (by omega) (by omega),
              p1 a (by omega) (by omega)]
      have o4 : ∀ a, a ≠ 70 → (a < 81 ∨ 86 ≤ a) → (a < H + 2 * n ∨ H + 4 * n ≤ a) → τ4 a = τ2 a := by
        intro a a1 a2 a3
        have b1 : a ≠ H + 3 * n + po.length := by
          have : po.length < n := by
            have := nodup_length_le (l := po ++ [w]) (n := n)
              (by
                rw [List.nodup_append]
                exact ⟨h.nodup, by simp, fun x hx y hy e => (h.mem w hw).1
                  (by simp at hy; subst e hy; exact hx) w0⟩)
              (by
                intro v hv
                rw [List.mem_append, List.mem_singleton] at hv
                rcases hv with hv | rfl
                exacts [h.lt v hv, hw])
            first
              | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
              | simpa using this
          omega
        rw [hτ4, update_of_ne a1, update_of_ne b1, update_of_ne (by omega),
          update_of_ne (by omega), update_of_ne (by omega), p3 a (by omega) (by omega)]
      clear_value τ4
      refine ⟨by omega, ⟨update pc w (po[j] + 2), po ++ [w],
        h.add hj hw hnb hne w0 hH e4 p70, ⟨[w], rfl⟩, ?_, by rw [update_self]; omega⟩, o4⟩
      intro v hv
      exact update_of_ne (fun e => hv (by rw [e]; exact w0)) _ _
    · have w0 : pc w ≠ 0 := by
        rw [p82, p3 11 (by omega) (by omega), p1 11 (by omega) (by omega), h11] at hle
        intro e; exact hle (by simp [e])
      refine r_skip ⟨by omega, ⟨pc, po, h.frame (fun a a1 a2 => ?_) ?_, ⟨[], by simp⟩,
        fun _ _ => rfl, w0⟩, ?_⟩
      · rw [p3 a (by omega) (by omega), p1 a (by omega) (by omega)]
      · rw [p3 70 (by omega) (by omega), p1 70 (by omega) (by omega)]
      · intro a a1 a2 a3
        exact p3 a (by omega) (by omega)
  -- the test
  have test : Runs V (.ifle 80 76 (.ifle 76 80 .skip parVisit) parVisit) τ1
      (fun t σ' => t ≤ 14 ∧
        (∃ pc' po', PQ n H fs ms pc' po' σ' ∧ (∃ ext, po' = po ++ ext) ∧
          (∀ v, pc v ≠ 0 → pc' v = pc v) ∧ (w + 2 ≠ pc po[j] → pc' w ≠ 0)) ∧
        (∀ a, a ≠ 70 → (a < 81 ∨ 86 ≤ a) → (a < H + 2 * n ∨ H + 4 * n ≤ a) → σ' a = τ1 a)) := by
    have c80 : τ1 80 = ((w + 2 : ℕ) : ℤ) := p80
    have c76 : τ1 76 = (pc po[j] : ℤ) := by rw [p1 76 (by omega) (by omega)]; exact h76
    refine r_ifle (fun h1 => r_ifle (fun h2 => ?_) (fun h2 => ?_)) (fun h1 => ?_)
    · rw [c80, c76] at h1 h2
      have eq : w + 2 = pc po[j] := by
        have a : w + 2 ≤ pc po[j] := by exact_mod_cast h1
        have b : pc po[j] ≤ w + 2 := by exact_mod_cast h2
        omega
      refine r_skip ⟨by omega, ⟨pc, po, h.frame (fun a a1 a2 => p1 a (by omega) (by omega))
        (p1 70 (by omega) (by omega)), ⟨[], by simp⟩, fun _ _ => rfl, fun c => absurd eq c⟩,
        fun a _ _ _ => rfl⟩
    · rw [c80, c76] at h2
      have ne : w + 2 ≠ pc po[j] := fun e => h2 (by rw [e])
      refine r_mono (visit τ1 (fun _ => rfl) ne) ?_
      rintro t σ' ⟨ht, ⟨pc', po', a, b, c, d⟩, o⟩
      exact ⟨by omega, ⟨pc', po', a, b, c, fun _ => d⟩, o⟩
    · rw [c80, c76] at h1
      have ne : w + 2 ≠ pc po[j] := fun e => h1 (by rw [e])
      refine r_mono (visit τ1 (fun _ => rfl) ne) ?_
      rintro t σ' ⟨ht, ⟨pc', po', a, b, c, d⟩, o⟩
      exact ⟨by omega, ⟨pc', po', a, b, c, fun _ => d⟩, o⟩
  refine r_seq (r_mono test ?_)
  rintro k τ5 ⟨hk, ⟨pc', po', hq', hext, hkeep, hcl⟩, o⟩
  have u78 : τ5 78 = (q : ℤ) := by
    rw [o 78 (by omega) (by omega) (by omega), p1 78 (by omega) (by omega)]; exact h78
  have u10 : τ5 10 = ((1 : ℕ) : ℤ) := by
    rw [o 10 (by omega) (by omega) (by omega), p1 10 (by omega) (by omega)]; exact h10
  have uq1 : τ5 (q + 1) = (nx : ℤ) := by
    rw [o _ (by omega) (by omega) (by omega), p1 _ (by omega) (by omega)]; exact hqn
  refine r_seq (r_addN q 1 u78 u10 (by omega) ?_)
  refine r_loadN (q + 1) (nx : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, uq1]) ?_
  refine ⟨by omega, ⟨pc', po', hq'.frame (fun a a1 a2 => ?_) ?_, hext, hkeep, hcl⟩,
    by rw [update_self], ?_⟩
  · rw [update_of_ne (by omega), update_of_ne (by omega)]
  · rw [update_of_ne (by omega), update_of_ne (by omega)]
  · intro a a1 a2 a3 a4
    rw [update_of_ne a3, update_of_ne (by omega), o a a1 (by omega) a4,
      p1 a (by omega) (by omega)]

/-- Closedness for the first `m` nodes of the queue. -/
def Closed (fs : List (ℕ × ℕ)) (pc : ℕ → ℕ) (po : List ℕ) (m : ℕ) : Prop :=
  ∀ i (h : i < po.length), i < m → ∀ w ∈ nbr fs po[i], w + 2 ≠ pc po[i] → pc w ≠ 0

theorem parNode_spec {V n H lo free m : ℕ} {fs ms} {pc : ℕ → ℕ} {po : List ℕ} {σ0 τ : Regs}
    (g : PIn n H lo free fs σ0 τ) (h : PQ n H fs ms pc po τ) (hcl : Closed fs pc po m)
    (hm : m < po.length) (h72 : τ 72 = (m : ℤ)) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hH : 100 ≤ H) (hlo : H + 18 * n ≤ lo) (hlf : lo ≤ free) (hV : H + 6 * n + free + 10 ≤ V) :
    Runs V parNode τ (fun t σ' => t ≤ 22 * (nbr fs po[m]).length + 20 ∧
      (∃ pc' po', PQ n H fs ms pc' po' σ' ∧ Closed fs pc' po' (m + 1) ∧ ∃ ext, po' = po ++ ext) ∧
      PIn n H lo free fs σ0 σ' ∧ σ' 72 = ((m + 1 : ℕ) : ℤ)) := by
  have hlen := nodup_length_le h.nodup h.lt
  have reg_ : ∀ x, x < 70 → τ x = σ0 x := fun x hx => g.frame x (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [reg_ 10 (by omega)]; exact g.r10
  have t11 : τ 11 = ((0 : ℕ) : ℤ) := by rw [reg_ 11 (by omega)]; exact g.r11
  have t22 : τ 22 = ((H + 2 * n : ℕ) : ℤ) := by rw [reg_ 22 (by omega)]; exact g.r22
  have t23 : τ 23 = ((H + 3 * n : ℕ) : ℤ) := by rw [reg_ 23 (by omega)]; exact g.r23
  have t27 : τ 27 = ((H + 7 * n : ℕ) : ℤ) := by rw [reg_ 27 (by omega)]; exact g.r27
  have t12 : τ 12 = ((2 : ℕ) : ℤ) := by rw [reg_ 12 (by omega)]; exact g.r12
  obtain ⟨v, hv⟩ : ∃ v, po[m] = v := ⟨_, rfl⟩
  have vn : v < n := h.lt v (hv ▸ List.getElem_mem hm)
  have lists' : Lists τ (H + 7 * n) n lo free (nbr fs) :=
    g.lists.frame (fun x h1 h2 => g.frame x (by omega) (by omega))
      (fun x h1 h2 => g.frame x (by omega) (by omega))
  obtain ⟨p, hp, hll⟩ := lists' v vn
  unfold parNode
  refine r_seq (r_addN (H + 3 * n) m t23 h72 (by omega) ?_)
  refine r_seq (r_loadN (H + 3 * n + m) (v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.q m hm, hv]) ?_)
  refine r_seq (r_addN (H + 2 * n) v (by simp (disch := omega) only [update_of_ne, t22])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H + 2 * n + v) (pc v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.par v vn]) ?_)
  refine r_seq (r_addN (H + 7 * n) v (by simp (disch := omega) only [update_of_ne, t27])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H + 7 * n + v) (p : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hp]) ?_)
  set τ1 := update (update (update (update (update (update τ 73 ((H + 3 * n + m : ℕ) : ℤ)) 74
    (v : ℤ)) 75 ((H + 2 * n + v : ℕ) : ℤ)) 76 (pc v : ℤ)) 77 ((H + 7 * n + v : ℕ) : ℤ)) 78
    (p : ℤ) with hτ1
  have p1 : ∀ a, (a < 73 ∨ 79 ≤ a) → τ1 a = τ a := by
    intro a ha
    rw [hτ1, update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
  have p74 : τ1 74 = (v : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p76 : τ1 76 = (pc v : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p78 : τ1 78 = (p : ℤ) := by rw [hτ1, update_self]
  clear_value τ1
  have hll1 : LL τ1 lo free p (nbr fs v) := hll.mono le_rfl (fun x h1 h2 => p1 x (by omega))
  have h1 : PQ n H fs ms pc po τ1 :=
    h.frame (fun a a1 a2 => p1 a (by omega)) (p1 70 (by omega))
  refine r_seq (r_mono (r_list (c := 20) (l := nbr fs v) (p := p) (lo := lo) (free := free)
    (Q := fun k σ' => k ≤ (nbr fs v).length * 22 + 1 ∧
      (∃ pc' po', PQ n H fs ms pc' po' σ' ∧ (∃ ext, po' = po ++ ext) ∧
        (∀ u, pc u ≠ 0 → pc' u = pc u) ∧ (∀ w ∈ nbr fs v, w + 2 ≠ pc v → pc' w ≠ 0)) ∧
      (∀ a, a ≠ 70 → (a < 78 ∨ 86 ≤ a) → (a < H + 2 * n ∨ H + 4 * n ≤ a) → σ' a = τ1 a))
    (fun done σ' => (∃ pc' po', PQ n H fs ms pc' po' σ' ∧ (∃ ext, po' = po ++ ext) ∧
        (∀ u, pc u ≠ 0 → pc' u = pc u) ∧ (∀ w ∈ done, w + 2 ≠ pc v → pc' w ≠ 0)) ∧
      (∀ a, a ≠ 70 → (a < 78 ∨ 86 ≤ a) → (a < H + 2 * n ∨ H + 4 * n ≤ a) → σ' a = τ1 a))
    (by omega) ⟨⟨pc, po, h1, ⟨[], by simp⟩, fun _ _ => rfl, by simp⟩, fun _ _ _ _ => rfl⟩ p78
    (by rw [p1 11 (by omega)]; exact t11) hll1 ?_ ?_) ?_)
  · rintro done w rest τ2 q nx el ⟨⟨pc2, po2, h2, ⟨ext, he⟩, hk2, hd2⟩, f2⟩ h78 hq1 hq2 hqv hqn h11
    have hmw : w ∈ nbr fs v := by rw [el]; simp
    have wn : w < n := nbr_lt hfs hmw
    have hm2 : m < po2.length := by rw [he, List.length_append]; omega
    have ev : po2[m] = v := by
      simp only [he]; rw [List.getElem_append_left hm]; exact hv
    have vne : pc v ≠ 0 := (h.mem v vn).1 (hv ▸ List.getElem_mem hm)
    have ecode : pc2 po2[m] = pc v := by rw [ev, hk2 v vne]
    have reg2 : ∀ x, x < 70 → τ2 x = σ0 x := fun x hx => by
      rw [f2 x (by omega) (by omega) (by omega), p1 x (by omega), reg_ x hx]
    refine r_mono (parNb_spec (w := w) (q := q) (nx := nx) h2 hm2 wn (ev ▸ hmw)
      (by rw [reg2 10 (by omega)]; exact g.r10) h11
      (by rw [reg2 12 (by omega)]; exact g.r12) (by rw [reg2 22 (by omega)]; exact g.r22)
      (by rw [reg2 23 (by omega)]; exact g.r23)
      (by rw [f2 74 (by omega) (by omega) (by omega), ev]; exact p74)
      (by rw [f2 76 (by omega) (by omega) (by omega), ecode]; exact p76)
      h78 hqv hqn (by omega) hH (by omega)) ?_
    rintro t σ' ⟨ht, ⟨pc3, po3, h3, ⟨ext3, he3⟩, hk3, hd3⟩, h78', f3⟩
    refine ⟨ht, ⟨⟨pc3, po3, h3, ⟨ext ++ ext3, by rw [he3, he, List.append_assoc]⟩, ?_, ?_⟩, ?_⟩,
      h78', ?_, ?_⟩
    · intro u hu
      rw [hk3 u (by rw [hk2 u hu]; exact hu), hk2 u hu]
    · intro x hx hxne
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have := hd2 x hx hxne
        rw [hk3 x this]; exact this
      · exact hd3 (by rw [ecode]; exact hxne)
    · intro a a1 a2 a3
      rw [f3 a a1 (by omega) (by omega) a3]
      exact f2 a a1 a2 a3
    · rw [f3 11 (by omega) (by omega) (by omega) (by omega)]; exact h11
    · intro x x1 x2
      exact f3 x (by omega) (by omega) (by omega) (by omega)
  · rintro k σ' hk ⟨hh, f⟩
    exact ⟨hk, hh, f⟩
  rintro k σ2 ⟨hk, ⟨pc2, po2, h2, ⟨ext, he⟩, hk2, hd2⟩, f2⟩
  have u72 : σ2 72 = (m : ℤ) := by
    rw [f2 72 (by omega) (by omega) (by omega), p1 72 (by omega)]; exact h72
  have u10 : σ2 10 = ((1 : ℕ) : ℤ) := by
    rw [f2 10 (by omega) (by omega) (by omega), p1 10 (by omega)]; exact t10
  refine r_addN m 1 u72 u10 (by omega) ?_
  have hlen2 := nodup_length_le h2.nodup h2.lt
  rw [hv]
  refine ⟨by omega, ⟨pc2, po2, h2.frame (fun a a1 a2 => update_of_ne (by omega) _ _)
    (update_of_ne (by omega) _ _), ?_, ext, he⟩, ?_, by rw [update_self]⟩
  · intro i hi hil w hw hne
    have hi' : i < po.length := by omega
    have ei : po2[i] = po[i] := by
      simp only [he]; rw [List.getElem_append_left hi']
    have inz : pc po[i] ≠ 0 :=
      (h.mem _ (h.lt _ (List.getElem_mem hi'))).1 (List.getElem_mem hi')
    rw [ei, hk2 _ inz] at hne
    rw [ei] at hw
    by_cases c : i < m
    · have := hcl i hi' c w hw hne
      rw [hk2 w this]; exact this
    · have : i = m := by omega
      subst this
      rw [hv] at hw hne
      exact hd2 w hw hne
  · refine ⟨g.r10, g.r11, g.r12, g.r22, g.r23, g.r27, g.lists, fun a a1 a2 => ?_⟩
    rw [update_of_ne (by omega), f2 a (by omega) (by omega) a2, p1 a (by omega)]
    exact g.frame a a1 a2

theorem _root_.MinDegST.Chains.chk_parBfs_spec {V n H lo free : ℕ} {fs ms} {pc : ℕ → ℕ} {po : List ℕ} {σ : Regs}
    (g : PIn n H lo free fs σ σ) (h : PQ n H fs ms pc po σ) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hH : 100 ≤ H) (hlo : H + 18 * n ≤ lo) (hlf : lo ≤ free) (hV : H + 6 * n + free + 10 ≤ V) :
    Runs V parBfs σ (fun t σ' => t ≤ 22 * n + 44 * fs.length + 10 ∧
      (∃ pc' po', ParCert n fs ms pc' po' ∧ (∀ v, pc' v ≤ n + 2) ∧ Arr σ' (H + 2 * n) n pc') ∧
      PFrame n H σ σ') := by
  unfold parBfs
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update σ 72 ((0 : ℕ) : ℤ) with hσ1
  have p1 : ∀ a, a ≠ 72 → σ1 a = σ a := fun a ha => update_of_ne ha _ _
  have g1 : PIn n H lo free fs σ σ1 :=
    ⟨g.r10, g.r11, g.r12, g.r22, g.r23, g.r27, g.lists, fun a a1 _ => p1 a (by omega)⟩
  have h1 : PQ n H fs ms pc po σ1 :=
    h.frame (fun a a1 a2 => p1 a (by omega)) (p1 70 (by omega))
  have dsum : ∀ l : List ℕ, l.Nodup → (l.map fun v => (nbr fs v).length).sum ≤ 2 * fs.length :=
    fun l hl => nbr_sum_list fs l hl
  refine r_whileP (fun P τ => PIn n H lo free fs σ τ ∧ ∃ m pc' po', PQ n H fs ms pc' po' τ ∧
      Closed fs pc' po' m ∧ m ≤ po'.length ∧ τ 72 = (m : ℤ) ∧
      P = 22 * (n - m) + 22 * (2 * fs.length - ((po'.take m).map fun v => (nbr fs v).length).sum))
    (22 * n + 44 * fs.length)
    ⟨g1, 0, pc, po, h1, fun _ _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _,
      by rw [hσ1, update_self], by simp; omega⟩ ?_ ?_
  · rintro P τ ⟨gt, m, pc2, po2, h2, hcl, hml, h72, rfl⟩ hlt
    have hm : m < po2.length := by
      rw [h72, h2.r70] at hlt; exact_mod_cast hlt
    have hlen := nodup_length_le h2.nodup h2.lt
    refine r_mono (parNode_spec gt h2 hcl hm h72 hfs hH hlo hlf hV) ?_
    rintro t σ' ⟨ht, ⟨pc3, po3, h3, hcl3, ⟨ext, he⟩⟩, g3, h72'⟩
    have hm3 : m + 1 ≤ po3.length := by rw [he, List.length_append]; omega
    have etake : po3.take (m + 1) = po2.take m ++ [po2[m]] := by
      rw [he, List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem hm]
    have hs := dsum (po3.take (m + 1)) (h3.nodup.sublist (List.take_sublist _ _))
    rw [etake, List.map_append, List.sum_append] at hs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    refine ⟨_, ⟨g3, m + 1, pc3, po3, h3, hcl3, hm3, h72', rfl⟩, ?_⟩
    rw [etake, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · rintro k P τ ⟨gt, m, pc2, po2, h2, hcl, hml, h72, rfl⟩ hnlt hk
    have em : m = po2.length := by
      rw [h72, h2.r70] at hnlt
      have : ¬ m < po2.length := by exact_mod_cast hnlt
      omega
    refine ⟨by omega, ⟨pc2, po2, ⟨h2.nodup, h2.lt, h2.mem, h2.src, h2.other, ?_⟩, h2.le, h2.par⟩,
      gt.frame⟩
    intro v hv w hw hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    exact hcl i hi (by omega) w hw hne

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_parBfs_spec := @MinDegST.Chains.chk_parBfs_spec
