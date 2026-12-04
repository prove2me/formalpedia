-- Prove2me | solution 1 for MinDegST.Chains.upd_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:41:54.741379+00:00
-- url     : https://prove2.me/submissions/851ec1bc-1645-4223-b1d5-058c34cde401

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

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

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

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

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

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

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

theorem sorted_snoc {f f' : ℕ → ℕ} {l : List ℕ} {o d : ℕ}
    (h : l.Pairwise (fun a b => f a ≤ f b)) (e : ∀ a ∈ l, f' a = f a) (eo : f' o = d)
    (hd : ∀ a ∈ l, f a ≤ d) : (l ++ [o]).Pairwise (fun a b => f' a ≤ f' b) := by
  rw [List.pairwise_append]
  refine ⟨h.imp_of_mem (fun ha hb hab => by rw [e _ ha, e _ hb]; exact hab), by simp, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  rw [hb, eo, e a ha]
  exact hd a ha

/-- Discover the node `v` from its child `c`. -/
theorem BQ.pushNode (g : Good D reg pc) (h : BQ D reg pc H T ord σ) {v c d : ℕ}
    (hv : v < D.n) (hr : reg v = 0) (h0 : T.dist v = 0) (hdl : d ≤ ord.length + 2)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hc : c < D.n) (hpc : pc c = v + 2)
    (ho : obj D.n reg c ∈ ord) (hd : d = T.dist (obj D.n reg c) + 1)
    (e1 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ' a =
      update (update (update σ (H + 11 * D.n + v) (d : ℤ)) (H + 10 * D.n + v) (c : ℤ))
        (H + 13 * D.n + ord.length) (v : ℤ) a)
    (e2 : σ' 90 = ((ord.length + 1 : ℕ) : ℤ)) :
    BQ D reg pc H ⟨update T.dist v d, update T.down v c, T.ew, T.ez⟩ (ord ++ [v]) σ' := by
  have hq := g.qn
  have hlen := h.len g
  have hd2 : 2 ≤ d := by have := h.two _ ho; omega
  have nm : v ∉ ord := h.fresh (by omega) h0
  have nd : (ord ++ [v]).Nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb e => nm (by simp at hb; subst e hb; exact ha)⟩
  have ltn : ∀ o ∈ ord ++ [v], o < D.n + D.rg.length := by
    intro o ho
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact h.lt o ho
    · omega
  have hlen' := nodup_length_le nd ltn
  rw [List.length_append, List.length_singleton] at hlen'
  have old : ∀ o ∈ ord, update T.dist v d o = T.dist o := fun o ho =>
    update_of_ne (fun e => nm (by rw [← e]; exact ho)) _ _
  refine ⟨nd, ltn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    show _ ↔ update T.dist v d o ≠ 0
    rw [List.mem_append, List.mem_singleton, update_apply]
    split_ifs with e
    · simp [e]; omega
    · rw [h.mem o ho]; simp [e]
  · exact sorted_snoc h.sorted old (update_self _ _ _) hmax
  · intro i hi
    show update T.dist v d _ ≤ _
    by_cases c' : i < ord.length
    · rw [List.getElem_append_left c', old _ (List.getElem_mem c')]; exact h.dle i c'
    · have ei : i = ord.length := by
        rw [List.length_append, List.length_singleton] at hi; omega
      subst ei
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero, update_self]
      exact hdl
  · intro o ho
    show 2 ≤ update T.dist v d o
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · rw [old o ho]; exact h.two o ho
    · rw [update_self]; exact hd2
  · intro j hj hm
    rw [List.mem_append, List.mem_singleton] at hm
    have hm' : D.n + j ∈ ord := hm.elim id (fun e => absurd e (by omega))
    obtain ⟨a, b, c'⟩ := h.snd_reg j hj hm'
    refine ⟨a, b, ?_⟩
    show (update T.dist v d (D.n + j) = 2 ∧ _) ∨ (reg (T.ez j) = 0 ∧ T.ez j ∈ ord ++ [v] ∧
      update T.dist v d (D.n + j) = update T.dist v d (T.ez j) + 1 ∧
      3 ≤ update T.dist v d (D.n + j))
    rw [old _ hm']
    refine c'.imp id (fun ⟨c1, c2, c3, c4⟩ => ⟨c1, List.mem_append_left _ c2, ?_, c4⟩)
    rw [old _ c2]; exact c3
  · intro u hu hm
    rw [List.mem_append, List.mem_singleton] at hm
    show reg u = 0 ∧ update T.down v c u < D.n ∧ pc (update T.down v c u) = u + 2 ∧
      obj D.n reg (update T.down v c u) ∈ ord ++ [v] ∧
      update T.dist v d u = update T.dist v d (obj D.n reg (update T.down v c u)) + 1
    by_cases e : u = v
    · subst e
      rw [update_self, update_self, old _ ho]
      exact ⟨hr, hc, hpc, List.mem_append_left _ ho, hd⟩
    · have hm' : u ∈ ord := hm.elim id (fun e' => absurd e' e)
      obtain ⟨a, b, c', d', e'⟩ := h.snd_node u hu hm'
      rw [update_of_ne e, old u hm', old _ d']
      exact ⟨a, b, c', List.mem_append_left _ d', e'⟩
  · intro o ho'
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega)]
    exact h.dist.update v d o ho'
  · intro u hu
    show σ' (H + 10 * D.n + u) = ((update T.down v c u : ℕ) : ℤ)
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega)]
    by_cases e : u = v
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne e]; exact h.down u hu
  · intro i hi
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega)]
    exact h.ew i hi
  · intro i hi
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega)]
    exact h.ez i hi
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [e1 _ (by omega) (by omega)]
    by_cases c' : i < ord.length
    · rw [List.getElem_append_left c', update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne (by omega)]
      exact h.q i c'
    · have ei : i = ord.length := by omega
      subst ei
      rw [update_self, List.getElem_append_right le_rfl]
      simp
  · rw [e2, List.length_append, List.length_singleton]

theorem Mono.refl (T : Tab) : Mono T T := fun _ _ => rfl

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

variable {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}

set_option maxHeartbeats 2000000 in
theorem _root_.MinDegST.Chains.chk_upd_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ0 σ : Regs}
    (s : Stat D reg pc H lo free σ0) (fr : SFrame D.n H σ0 σ) {T : Tab} {ord : List ℕ}
    (h : BQ D reg pc H T ord σ) {m c d : ℕ} (hm : m < ord.length) (hd : d = T.dist ord[m] + 1)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hc : c < D.n) (h79 : σ 79 = (c : ℤ)) (h76 : σ 76 = (d : ℤ))
    (hobj : obj D.n reg c = ord[m]) :
    Runs V upd σ (fun t σ' => t ≤ 24 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ o ∈ ord', T'.dist o ≤ d) ∧
        (∀ X, pc c = X + 2 → reg X = 0 → T'.dist X ≠ 0 ∧ T'.dist X ≤ d)) ∧
      UFr D.n H σ σ') := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have creg : ∀ x, x < 50 → σ x = σ0 x := fun x hx => fr x (by omega) (by omega)
  have cc := s.c
  have mo : ord[m] ∈ ord := List.getElem_mem hm
  have dm := h.dle m hm
  have mlen := h.len g
  have dlen : d ≤ ord.length + 2 := by omega
  have cpar : σ (H + 2 * D.n + c) = (pc c : ℤ) := by
    rw [fr _ (by omega) (by omega)]; exact s.par c hc
  have pcle := g.pcle c
  have keep : ∀ τ : Regs, (∀ a, a ≠ 81 → a ≠ 82 → a ≠ 83 → a ≠ 84 → a ≠ 85 → a ≠ 86 → τ a = σ a) →
      (∀ X, pc c = X + 2 → reg X = 0 → T.dist X ≠ 0 ∧ T.dist X ≤ d) →
      (∃ T' ord', BQ D reg pc H T' ord' τ ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ o ∈ ord', T'.dist o ≤ d) ∧
        (∀ X, pc c = X + 2 → reg X = 0 → T'.dist X ≠ 0 ∧ T'.dist X ≤ d)) ∧ UFr D.n H σ τ := by
    intro τ e hh
    refine ⟨⟨T, ord, h.frame g (fun a a1 a2 => e a (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) (e 90 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)), ⟨[], by simp⟩, Mono.refl T, hmax, hh⟩, ?_⟩
    intro a _ a2 _
    exact e a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold upd
  refine r_seq (r_addN (H + 2 * D.n) c (by rw [creg 22 (by omega)]; exact cc.r22) h79 (by omega) ?_)
  refine r_seq (r_loadN (H + 2 * D.n + c) (pc c : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, cpar]) ?_)
  set σ1 := update (update σ 81 ((H + 2 * D.n + c : ℕ) : ℤ)) 82 (pc c : ℤ) with hσ1
  have p1 : ∀ a, a ≠ 81 → a ≠ 82 → σ1 a = σ a := fun a a1 a2 => by
    rw [hσ1, update_of_ne a2, update_of_ne a1]
  have p82 : σ1 82 = (pc c : ℤ) := by rw [hσ1, update_self]
  clear_value σ1
  have p12 : σ1 12 = ((2 : ℕ) : ℤ) := by
    rw [p1 12 (by omega) (by omega), creg 12 (by omega)]; exact cc.r12
  refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
  swap
  · refine r_skip ⟨by omega, keep σ1 (fun a a1 a2 _ _ _ _ => p1 a a1 a2) (fun X hX => ?_)⟩
    rw [p12, p82] at h1
    exact absurd (by exact_mod_cast (show 2 ≤ pc c by omega)) h1
  have two_le : 2 ≤ pc c := by
    rw [p12, p82] at h1; exact_mod_cast h1
  obtain ⟨X, hX⟩ : ∃ X, pc c = X + 2 := ⟨pc c - 2, by omega⟩
  have Xn : X < D.n := g.parlt c X hX
  refine r_seq (r_subN (pc c) 2 p82 p12 two_le (by omega) ?_)
  have eX : pc c - 2 = X := by omega
  rw [eX]
  refine r_seq (r_addN (H + D.n) X
    (by simp (disch := omega) only [update_of_ne, p1, creg, cc.r21])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  have rX : σ (H + D.n + X) = (reg X : ℤ) := by
    rw [fr _ (by omega) (by omega)]; exact s.reg X Xn
  refine r_seq (r_loadN (H + D.n + X) (reg X : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, p1, rX]) ?_)
  set σ2 := update (update (update σ1 83 (X : ℤ)) 84 ((H + D.n + X : ℕ) : ℤ)) 84 (reg X : ℤ) with hσ2
  have p2 : ∀ a, a ≠ 81 → a ≠ 82 → a ≠ 83 → a ≠ 84 → σ2 a = σ a := fun a a1 a2 a3 a4 => by
    rw [hσ2, update_of_ne a4, update_of_ne a4, update_of_ne a3, p1 a a1 a2]
  have q84 : σ2 84 = (reg X : ℤ) := by rw [hσ2, update_self]
  have q83 : σ2 83 = (X : ℤ) := by
    rw [hσ2, update_of_ne (by omega), update_of_ne (by omega), update_self]
  clear_value σ2
  have q11 : σ2 11 = ((0 : ℕ) : ℤ) := by
    rw [p2 11 (by omega) (by omega) (by omega) (by omega), creg 11 (by omega)]; exact cc.r11
  refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
  swap
  · refine r_skip ⟨by omega, keep σ2 (fun a a1 a2 a3 a4 _ _ => p2 a a1 a2 a3 a4) (fun Y hY r => ?_)⟩
    have : Y = X := by omega
    subst this
    rw [q84, q11, r] at h2
    exact absurd le_rfl h2
  have rX0 : reg X = 0 := by
    rw [q84, q11] at h2
    have : reg X ≤ 0 := by exact_mod_cast h2
    omega
  have h2' : BQ D reg pc H T ord σ2 := h.frame g
    (fun a a1 a2 => p2 a (by omega) (by omega) (by omega) (by omega))
    (p2 90 (by omega) (by omega) (by omega) (by omega))
  have dX : σ2 (H + 11 * D.n + X) = (T.dist X : ℤ) := h2'.dist X (by omega)
  refine r_seq (r_addN (H + 11 * D.n) X
    (by rw [p2 31 (by omega) (by omega) (by omega) (by omega), creg 31 (by omega)]; exact cc.r31)
    q83 (by omega) ?_)
  refine r_seq (r_loadN (H + 11 * D.n + X) (T.dist X : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, dX]) ?_)
  set σ3 := update (update σ2 85 ((H + 11 * D.n + X : ℕ) : ℤ)) 86 (T.dist X : ℤ) with hσ3
  have p3 : ∀ a, a ≠ 81 → a ≠ 82 → a ≠ 83 → a ≠ 84 → a ≠ 85 → a ≠ 86 → σ3 a = σ a :=
    fun a a1 a2 a3 a4 a5 a6 => by rw [hσ3, update_of_ne a6, update_of_ne a5, p2 a a1 a2 a3 a4]
  have s86 : σ3 86 = (T.dist X : ℤ) := by rw [hσ3, update_self]
  have s85 : σ3 85 = ((H + 11 * D.n + X : ℕ) : ℤ) := by
    rw [hσ3, update_of_ne (by omega), update_self]
  have s83 : σ3 83 = (X : ℤ) := by
    rw [hσ3, update_of_ne (by omega), update_of_ne (by omega)]; exact q83
  clear_value σ3
  have s11 : σ3 11 = ((0 : ℕ) : ℤ) := by
    rw [p3 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      creg 11 (by omega)]; exact cc.r11
  refine r_ifle (fun h3 => ?_) (fun h3 => ?_)
  swap
  · refine r_skip ⟨by omega, keep σ3 p3 (fun Y hY r => ?_)⟩
    have : Y = X := by omega
    subst this
    have nz : T.dist Y ≠ 0 := by
      rw [s86, s11] at h3
      intro e; exact h3 (by simp [e])
    exact ⟨nz, hmax _ ((h.mem Y (by omega)).2 nz)⟩
  have X0 : T.dist X = 0 := by
    rw [s86, s11] at h3
    have : T.dist X ≤ 0 := by exact_mod_cast h3
    omega
  have t3 : ∀ a, a < 76 → σ3 a = σ a := fun a ha =>
    p3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s76 : σ3 76 = (d : ℤ) := by
    rw [p3 76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h76
  have s79 : σ3 79 = (c : ℤ) := by
    rw [p3 79 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h79
  have s90 : σ3 90 = (ord.length : ℤ) := by
    rw [p3 90 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r90
  have s30 : σ3 30 = ((H + 10 * D.n : ℕ) : ℤ) := by rw [t3 30 (by omega), creg 30 (by omega)]; exact cc.r30
  have s32 : σ3 32 = ((H + 13 * D.n : ℕ) : ℤ) := by rw [t3 32 (by omega), creg 32 (by omega)]; exact cc.r32
  have s10 : σ3 10 = ((1 : ℕ) : ℤ) := by rw [t3 10 (by omega), creg 10 (by omega)]; exact cc.r10
  have b2 : ord.length < D.n + D.rg.length := by
    have nm := h.fresh (o := X) (by omega) X0
    have := nodup_length_le (l := ord ++ [X]) (n := D.n + D.rg.length)
      (by
        rw [List.nodup_append]
        exact ⟨h.nodup, by simp, fun x hx y hy e0 => nm (by simp at hy; subst e0 hy; exact hx)⟩)
      (by
        intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h.lt x hx
        · omega)
    first
      | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
      | simpa using this
  unfold updNew
  refine r_seq (r_storeN (H + 11 * D.n + X) (d : ℤ) s85 s76 ?_)
  refine r_seq (r_addN (H + 10 * D.n) X (by simp (disch := omega) only [update_of_ne, s30])
    (by simp (disch := omega) only [update_of_ne, s83]) (by omega) ?_)
  refine r_seq (r_storeN (H + 10 * D.n + X) (c : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, s79]) ?_)
  refine r_seq (r_addN (H + 13 * D.n) ord.length (by simp (disch := omega) only [update_of_ne, s32])
    (by simp (disch := omega) only [update_of_ne, s90]) (by omega) ?_)
  refine r_seq (r_storeN (H + 13 * D.n + ord.length) (X : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, s83]) ?_)
  refine r_addN ord.length 1 (by simp (disch := omega) only [update_of_ne, s90])
    (by simp (disch := omega) only [update_of_ne, s10]) (by omega) ?_
  set σ4 := update (update (update (update (update (update σ3 (H + 11 * D.n + X) (d : ℤ)) 87
    ((H + 10 * D.n + X : ℕ) : ℤ)) (H + 10 * D.n + X) (c : ℤ)) 88 ((H + 13 * D.n + ord.length : ℕ) : ℤ))
    (H + 13 * D.n + ord.length) (X : ℤ)) 90 ((ord.length + 1 : ℕ) : ℤ) with hσ4
  have s90' : σ4 90 = ((ord.length + 1 : ℕ) : ℤ) := by rw [hσ4, update_self]
  have e4 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ4 a =
      update (update (update σ (H + 11 * D.n + X) (d : ℤ)) (H + 10 * D.n + X) (c : ℤ))
        (H + 13 * D.n + ord.length) (X : ℤ) a := by
    intro a a1 a2
    have cong : ∀ (f g : Regs) (x : ℕ) (v : ℤ), (a ≠ x → f a = g a) →
        update f x v a = update g x v a := by
      intro f g x v hh
      by_cases c0 : a = x
      · rw [c0, update_self, update_self]
      · rw [update_of_ne c0, update_of_ne c0]; exact hh c0
    rw [hσ4, update_of_ne (by omega : a ≠ 90)]
    refine cong _ _ _ _ (fun _ => ?_)
    rw [update_of_ne (by omega : a ≠ 88)]
    refine cong _ _ _ _ (fun _ => ?_)
    rw [update_of_ne (by omega : a ≠ 87)]
    refine cong _ _ _ _ (fun _ => ?_)
    exact p3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have o4 : ∀ a, a ≠ 90 → (a < 81 ∨ 89 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) → σ4 a = σ a := by
    intro a a1 a2 a3
    rw [hσ4]
    repeat rw [update_of_ne (by omega)]
    exact p3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  clear_value σ4
  have hpush := h.pushNode (σ' := σ4) g Xn rX0 X0 dlen hmax hc hX (hobj ▸ mo)
    (by simp only [hobj]; exact hd) e4 s90'
  refine ⟨by omega, ⟨_, _, hpush, ⟨[X], rfl⟩, Mono.upd X0, ?_, ?_⟩, o4⟩
  · intro o ho
    show update T.dist X d o ≤ d
    rw [update_apply]; split_ifs with e
    · exact le_rfl
    · rw [List.mem_append, List.mem_singleton] at ho
      exact hmax o (ho.resolve_right e)
  · intro Y hY _
    have : Y = X := by omega
    subst this
    show update T.dist Y d Y ≠ 0 ∧ update T.dist Y d Y ≤ d
    rw [update_self]; omega

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_upd_spec := @MinDegST.Chains.chk_upd_spec
