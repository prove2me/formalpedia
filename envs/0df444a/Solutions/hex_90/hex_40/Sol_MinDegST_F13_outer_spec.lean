-- Prove2me | solution 1 for MinDegST.F13.outer_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T18:14:58.501763+00:00
-- url     : https://prove2.me/submissions/9089c5b5-585a-4742-9eb9-0421f0ed8fff

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
import Theorems.hex_14.hex_6d.Thm_MinDegST_Reg_bfs_spec
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram
import Theorems.hex_93.hex_00.Thm_MinDegST_Red_rprocess_spec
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

theorem mem_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {u v : ℕ} :
    u ∈ cls cov rep v ↔ u ∈ cov ∧ rep u = rep v := by simp [cls]

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

/-- Cover the node `p` as a singleton class. -/
theorem UF.cover (h : UF T pr cov up rep sz top) {p : ℕ} (hp : p ∈ T) (hn : p ∉ cov) :
    UF T pr (insert p cov) (update up p p) (update rep p p) (update sz p 1) (update top p p) ∧
      cls (insert p cov) (update rep p p) p = {p} ∧
      (∀ v ∈ cov, cls (insert p cov) (update rep p p) v = cls cov rep v) ∧
      pot T (insert p cov) (update up p p) + 1 = pot T cov up := by
  have ne : ∀ v ∈ cov, v ≠ p := fun v hv e => hn (e ▸ hv)
  have hrep : ∀ v ∈ cov, rep v ≠ p := fun v hv => ne _ (h.rep_cov v hv)
  have c1 : cls (insert p cov) (update rep p p) p = {p} := by
    ext u
    rw [mem_cls, Finset.mem_insert, Finset.mem_singleton, update_self]
    constructor
    · rintro ⟨hu | hu, e⟩
      · exact hu
      · rw [update_of_ne (ne u hu)] at e
        exact absurd e (hrep u hu)
    · rintro rfl; exact ⟨Or.inl rfl, update_self ..⟩
  have c2 : ∀ v ∈ cov, cls (insert p cov) (update rep p p) v = cls cov rep v := by
    intro v hv
    ext u
    rw [mem_cls, mem_cls, Finset.mem_insert, update_of_ne (ne v hv)]
    constructor
    · rintro ⟨rfl | hu, e⟩
      · rw [update_self] at e
        exact absurd e.symm (hrep v hv)
      · rw [update_of_ne (ne u hu)] at e
        exact ⟨hu, e⟩
    · rintro ⟨hu, e⟩
      exact ⟨Or.inr hu, by rw [update_of_ne (ne u hu)]; exact e⟩
  have hup : ∀ v ∈ cov, update up p p v = up v := fun v hv => update_of_ne (ne v hv) ..
  refine ⟨?_, c1, c2, ?_⟩
  · constructor
    · exact Finset.insert_subset hp h.sub
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.mem_insert_self _ _
      · rw [update_of_ne (ne v hv)]; exact Finset.mem_insert_of_mem (h.rep_cov v hv)
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.mem_insert_self _ _
      · rw [hup v hv]; exact Finset.mem_insert_of_mem (h.up_cov v hv)
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]
      · rw [hup v hv, update_of_ne (ne _ (h.up_cov v hv)), update_of_ne (ne v hv)]
        exact h.rep_up v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; exact update_self ..
      · rw [hup v hv, update_of_ne (ne v hv)]; exact h.root v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self, update_self]
      · rw [update_of_ne (ne v hv), hup _ (h.rep_cov v hv)]; exact h.up_rep v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro e; exact absurd (update_self ..) e
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), update_of_ne (ne _ (h.up_cov v hv))]
        exact h.size_up v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]
      · rw [update_of_ne (ne v hv)]; exact h.sz_pos v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.card_pos.2 ⟨v, hp⟩
      · rw [update_of_ne (ne v hv)]; exact h.sz_le v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; rw [update_self, c1, Finset.card_singleton]
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.sz_root v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; rw [update_self, c1]; exact Finset.mem_singleton_self _
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.top_mem v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _ u hu hne
        rw [c1, Finset.mem_singleton] at hu
        rw [update_self] at hne
        exact absurd hu hne
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.top_par v hv e
  · unfold pot
    have e : (insert p cov).filter (fun v => update up p p v = v)
        = insert p (cov.filter fun v => up v = v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, e⟩
        · exact Or.inl rfl
        · rw [hup v hv] at e; exact Or.inr ⟨hv, e⟩
      · rintro (rfl | ⟨hv, e⟩)
        · exact ⟨Or.inl rfl, update_self ..⟩
        · exact ⟨Or.inr hv, by rw [hup v hv]; exact e⟩
    rw [e, Finset.card_insert_of_notMem (fun h' => hn (Finset.mem_filter.1 h').1),
      Finset.card_insert_of_notMem hn]
    have : (insert p cov).card ≤ T.card := Finset.card_le_card (Finset.insert_subset hp h.sub)
    rw [Finset.card_insert_of_notMem hn] at this
    omega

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

theorem Inst.card_le {n H0 V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    (g : Inst n H0 V T r pr dep) : T.card ≤ n := by
  have : T ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (g.sub v hv)
  simpa using Finset.card_le_card this

theorem UMem.frame {n H0 : ℕ} {T : Finset ℕ} {pr dep : ℕ → ℕ} {σ σ' : Regs} {cov : Finset ℕ}
    {up sz top : ℕ → ℕ} {qc : List ℕ} (h : UMem n H0 T pr dep σ cov up sz top qc)
    (hT : ∀ v ∈ T, v < n) (hc : cov ⊆ T) (hl : qc.length ≤ n) (hH : 128 ≤ H0)
    (e41 : σ' 41 = σ 41)
    (e : ∀ a, H0 + 4 * n ≤ a → a < H0 + 11 * n → (a < H0 + 9 * n ∨ H0 + 10 * n ≤ a) →
      σ' a = σ a) : UMem n H0 T pr dep σ' cov up sz top qc where
  up_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.up_mem v hv
  sz_mem v hv := by
    have := hT v (hc hv)
    rw [e _ (by omega) (by omega) (by omega)]; exact h.sz_mem v hv
  top_mem v hv hr := by
    have := hT v (hc hv)
    rw [e _ (by omega) (by omega) (by omega)]; exact h.top_mem v hv hr
  par_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.par_mem v hv
  dep_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.dep_mem v hv
  q_mem i hi := by
    rw [e _ (by omega) (by omega) (by omega)]; exact h.q_mem i hi
  tail := by rw [e41]; exact h.tail
  q_nodup := h.q_nodup
  q_set := h.q_set

theorem UMem.len_le {n H0 : ℕ} {T : Finset ℕ} {pr dep : ℕ → ℕ} {σ : Regs} {cov : Finset ℕ}
    {up sz top : ℕ → ℕ} {qc : List ℕ} (h : UMem n H0 T pr dep σ cov up sz top qc)
    (hc : cov ⊆ T) : qc.length ≤ T.card := by
  rw [← List.toFinset_card_of_nodup h.q_nodup]
  refine Finset.card_le_card (fun v hv => hc ?_)
  exact (h.q_set v).1 (List.mem_toFinset.1 hv)

/-! ## `find` -/

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end findsec

/-! ## `cover` and `union` -/

section uops
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

theorem cover_spec (g : Inst n H0 V T r pr dep) (c : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    {p : ℕ} (hp : p ∈ T) (hn : p ∉ cov) (h61 : σ 61 = (p : ℤ)) :
    Runs V cover σ (fun t σ' => t = 10 ∧
      UMem n H0 T pr dep σ' (insert p cov) (update up p p) (update sz p 1) (update top p p)
        (qc ++ [p]) ∧
      UFrame n H0 T σ σ' ∧ (∀ a, a < 41 ∨ (42 ≤ a ∧ a < 62) ∨ (65 ≤ a ∧ a < 128) →
        σ' a = σ a)) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hpn := g.sub p hp
  have hlen : qc.length < n := by
    have h1 : (qc ++ [p]).Nodup := by
      refine m.q_nodup.append (List.nodup_singleton _) ?_
      intro v hv hv'
      rw [List.mem_singleton] at hv'
      exact hn ((m.q_set p).1 (hv' ▸ hv))
    have h2 : (qc ++ [p]).toFinset ⊆ T := by
      intro v hv
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact u.sub ((m.q_set v).1 hv)
      · exact hp
    have := Finset.card_le_card h2
    rw [List.toFinset_card_of_nodup h1, List.length_append, List.length_singleton] at this
    omega
  have h11 := c.r11
  have h12 := c.r12
  have h13 := c.r13
  have h15 := c.r15
  have h3 := c.r3
  have h41 := m.tail
  unfold cover
  refine r_seq (r_addN (H0 + 6 * n) p h11 h61 (by omega) ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h61])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 6 * n + p) ((p + 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN (H0 + 7 * n) p (by simp (disch := omega) only [update_of_ne, h12])
    (by simp (disch := omega) only [update_of_ne, h61]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 7 * n + p) ((1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) ?_)
  refine r_seq (r_addN (H0 + 8 * n) p (by simp (disch := omega) only [update_of_ne, h13])
    (by simp (disch := omega) only [update_of_ne, h61]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 8 * n + p) (p : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h61]) ?_)
  refine r_seq (r_addN (H0 + 10 * n) qc.length (by simp (disch := omega) only [update_of_ne, h15])
    (by simp (disch := omega) only [update_of_ne, h41]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 10 * n + qc.length) (p : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h61]) ?_)
  refine r_addN qc.length 1 (by simp (disch := omega) only [update_of_ne, h41])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
  have hcov : ∀ v ∈ cov, v ≠ p := fun v hv e => hn (e ▸ hv)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · constructor
    · intro v hv
      have := g.sub v hv
      by_cases e : v = p
      · subst e
        rw [if_pos (Finset.mem_insert_self _ _), update_self]
        simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne, Finset.mem_insert]
        rw [m.up_mem v hv]
        simp [e]
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp (disch := omega) only [update_of_ne, update_self]
      · have := g.sub v (u.sub hv)
        have := hcov v hv
        simp (disch := omega) only [update_of_ne]
        exact m.sz_mem v hv
    · intro v hv hr
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp (disch := omega) only [update_of_ne, update_self]
      · have := g.sub v (u.sub hv)
        have := hcov v hv
        rw [update_of_ne this] at hr
        simp (disch := omega) only [update_of_ne]
        exact m.top_mem v hv hr
    · intro v hv
      have := g.sub v hv
      simp (disch := omega) only [update_of_ne]
      exact m.par_mem v hv
    · intro v hv
      have := g.sub v hv
      simp (disch := omega) only [update_of_ne]
      exact m.dep_mem v hv
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases e : i = qc.length
      · subst e
        rw [List.getElem_append_right (le_refl _)]
        simp (disch := omega) only [update_of_ne, update_self]
        simp
      · have hi' : i < qc.length := by omega
        rw [List.getElem_append_left hi']
        simp (disch := omega) only [update_of_ne]
        exact m.q_mem i hi'
    · rw [update_self, List.length_append, List.length_singleton]
    · refine m.q_nodup.append (List.nodup_singleton _) ?_
      intro v hv hv'
      rw [List.mem_singleton] at hv'
      exact hn ((m.q_set p).1 (hv' ▸ hv))
    · intro v
      rw [List.mem_append, List.mem_singleton, Finset.mem_insert, m.q_set]
      exact or_comm
  · intro a h1 h2 h3
    have := h2 p hp
    simp (disch := omega) only [update_of_ne]
  · intro a ha
    simp (disch := omega) only [update_of_ne]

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

theorem Stat.frame {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : Stat n H0 k j lo hi T adj fl dF σ) (hT : ∀ v ∈ T, v < n)
    (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (er : ∀ a, a < 21 ∨ a = 24 → σ' a = σ a)
    (em : ∀ a, (H0 ≤ a ∧ a < H0 + 3 * n) ∨ lo ≤ a → σ' a = σ a) :
    Stat n H0 k j lo hi T adj fl dF σ' where
  cn := h.cn.frame (fun a ha => er a (by omega))
  r20 := by rw [er 20 (by omega)]; exact h.r20
  g v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  f v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  d v hv := by
    have := hT v hv
    rw [em _ (by omega)]; exact h.d v hv

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

theorem BFrame.reg {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : BFrame n H0 T σ σ')
    (hH : 128 ≤ H0) {a : ℕ} (ha : a < 31 ∨ (41 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega)

theorem BFrame.stat {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : BFrame n H0 T σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo) :
    Stat n H0 k j lo hi T adj fl dF σ' := by
  refine s.frame hT hH hlo (fun a ha => h.reg hH (by omega)) (fun a ha => ?_)
  refine h a (by omega) (fun v hv => ?_) (by omega)
  have := hT v hv
  omega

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

/-- The singletons of the slack nodes. -/
theorem fam_id (cov : Finset ℕ) (rep : ℕ → ℕ) (h : ∀ v ∈ cov, rep v = v) :
    fam cov rep = cov.image fun v => {v} := by
  refine Finset.image_congr (fun v hv => ?_)
  ext u
  rw [mem_cls, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, e⟩
    rwa [h u hu, h v hv] at e
  · rintro rfl
    exact ⟨hv, rfl⟩

theorem UF.empty (T : Finset ℕ) (pr up rep sz top : ℕ → ℕ) : UF T pr ∅ up rep sz top := by
  constructor <;> simp

/-! ## The frame of the whole procedure -/

theorem CFrame.reg {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : CFrame n H0 T wp σ σ') (hH : 128 ≤ H0) (hwp : 128 ≤ wp) {a : ℕ}
    (ha : a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ (90 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega) (by omega)

theorem CFrame.stat {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {wp : ℕ} {σ σ' : Regs} (h : CFrame n H0 T wp σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hc : T.card ≤ n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (hwp : H0 + 13 * n ≤ wp) (hwp' : wp + 2 * T.card ≤ lo) :
    Stat n H0 k j lo hi T adj fl dF σ' := by
  refine s.frame hT hH hlo (fun a ha => h.reg hH (by omega) (by omega)) (fun a ha => ?_)
  refine h a (by omega) (fun v hv => ?_) (by omega) (by omega)
  have := hT v hv
  omega

/-! ## Initial regions -/

theorem initCov_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) {ql : List ℕ} (Q : QMem n H0 j pr dep T ql σ)
    (hql : ql.toFinset = T) (hup : ∀ v ∈ T, σ (H0 + 6 * n + v) = 0) :
    Runs V initCov σ (fun t σ' => t ≤ 25 * T.card + 5 ∧ (∀ wp, CFrame n H0 T wp σ σ') ∧
      (∀ a, (H0 + 3 * n ≤ a ∧ a < H0 + 6 * n) ∨ (H0 + 9 * n ≤ a ∧ a < H0 + 10 * n) ∨
        (H0 + 11 * n ≤ a ∧ a < H0 + 13 * n) ∨ a = 31 ∨ a = 22 ∨ a = 23 → σ' a = σ a) ∧
      ∃ cov up rep sz top qc, UF T pr cov up rep sz top ∧
        UMem n H0 T pr dep σ' cov up sz top qc ∧
        fam cov rep = init T (fun v => dF v ≤ k)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have h3 := S.cn.r3
  have hlen : ql.length = T.card := by
    rw [← hql, List.toFinset_card_of_nodup Q.nodup]
  have hmemT : ∀ v, v ∈ ql ↔ v ∈ T := fun v => by rw [← hql, List.mem_toFinset]
  unfold initCov
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update σ 32 0) 41 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 32 → a ≠ 41 → σ1 a = σ a := by
    intro a h1 h2
    rw [hσ1, update_of_ne h2, update_of_ne h1]
  refine r_whileP (fun p τ => (∀ a, (a < 32 ∨ (36 ≤ a ∧ a < 41) ∨ 71 ≤ a) →
        (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
        (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → τ a = σ a) ∧
      ∃ i cov up rep sz top qc, i ≤ ql.length ∧ τ 32 = (i : ℤ) ∧ UF T pr cov up rep sz top ∧
        UMem n H0 T pr dep τ cov up sz top qc ∧ (∀ v ∈ cov, rep v = v) ∧
        (∀ v, v ∈ cov ↔ v ∈ ql.take i ∧ dF v ≤ k) ∧ 20 * (ql.length - i) ≤ p)
    (20 * ql.length) ?_ ?_ ?_
  · refine ⟨fun a h1 _ _ => k1 a (by omega) (by omega), 0, ∅, id, id, id, id, [], by omega,
      by rw [hσ1]; simp, UF.empty .., ?_, by simp, by simp, by omega⟩
    constructor
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega), hup v hv]
      simp
    · simp
    · simp
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega)]
      exact Q.par v ((hmemT v).2 hv)
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega)]
      exact Q.dp v ((hmemT v).2 hv)
    · simp
    · rw [hσ1, update_self]; simp
    · simp
    · simp
  · rintro p τ ⟨fτ, i, cov, up, rep, sz, top, qc, hi', h32, u, m, hrep, hcov, hp⟩ hlt
    have t31 : τ 31 = (ql.length : ℤ) := by
      rw [fτ 31 (by omega) (fun v _ => by omega) (by omega)]; exact Q.cnt
    have hilt : i < ql.length := by
      rw [h32, t31] at hlt; exact_mod_cast hlt
    obtain ⟨v, hv⟩ : ∃ v, v = ql[i]'hilt := ⟨_, rfl⟩
    have hvq : v ∈ ql := hv ▸ List.getElem_mem hilt
    have hvT := (hmemT v).1 hvq
    have hvn := g.sub v hvT
    have hin : i < n := by omega
    have creg : ∀ a, a < 32 → τ a = σ a := fun a ha =>
      fτ a (by omega) (fun v _ => by omega) (by omega)
    have t14 : τ 14 = ((H0 + 9 * n : ℕ) : ℤ) := by rw [creg 14 (by omega)]; exact S.cn.r14
    have t7 : τ 7 = ((H0 + 2 * n : ℕ) : ℤ) := by rw [creg 7 (by omega)]; exact S.cn.r7
    have t24 : τ 24 = (k : ℤ) := by rw [creg 24 (by omega)]; exact S.cn.r24
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [creg 3 (by omega)]; exact h3
    have eq : τ (H0 + 9 * n + i) = (v : ℤ) := by
      rw [fτ _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega), Q.q i hilt, hv]
    have ed : τ (H0 + 2 * n + v) = (dF v : ℤ) := by
      rw [fτ _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega)]
      exact S.d v hvT
    have hvtake : v ∉ ql.take i := by
      have h := Q.nodup
      rw [← List.take_append_drop i ql, List.nodup_append] at h
      intro hm
      refine h.2.2 v hm v ?_ rfl
      rw [List.drop_eq_getElem_cons hilt, ← hv]; exact List.mem_cons_self
    have htake : ql.take (i + 1) = ql.take i ++ [v] := by
      rw [List.take_succ_eq_append_getElem hilt, ← hv]
    have hvc : v ∉ cov := fun h => hvtake ((hcov v).1 h).1
    unfold initBody
    refine r_seq (r_addN (H0 + 9 * n) i t14 h32 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 9 * n + i) (v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN (H0 + 2 * n) v (by simp (disch := omega) only [update_of_ne, t7])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 2 * n + v) (dF v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, ed]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update τ 34 ((H0 + 9 * n + i : ℕ) : ℤ))
        33 (v : ℤ)) 34 ((H0 + 2 * n + v : ℕ) : ℤ)) 35 (dF v : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a < 33 ∨ 36 ≤ a → τ1 a = τ a := by
      intro a ha
      rw [hτ1]
      simp (disch := omega) only [update_of_ne]
    have q35 : τ1 35 = (dF v : ℤ) := by rw [hτ1, update_self]
    have q33 : τ1 33 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q24 : τ1 24 = (k : ℤ) := by rw [e1 24 (by omega)]; exact t24
    have m1 : UMem n H0 T pr dep τ1 cov up sz top qc :=
      m.frame g.sub u.sub (le_trans (m.len_le u.sub) hTn) hH (e1 41 (by omega))
        (fun a h1 _ _ => e1 a (by omega))
    have c1 : Const n H0 k τ1 := S.cn.frame (fun a ha => by
      rw [e1 a (by omega), creg a (by omega)])
    have hif : Runs V (.ifle 35 24 (.seq (.copy 61 33) cover) .skip) τ1 (fun t σ' => t ≤ 13 ∧
        (∀ a, (a < 32 ∨ (36 ≤ a ∧ a < 41) ∨ 71 ≤ a) →
          (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
          (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → σ' a = τ1 a) ∧ σ' 32 = τ1 32 ∧ σ' 3 = τ1 3 ∧
        ∃ cov' up' rep' sz' top' qc', UF T pr cov' up' rep' sz' top' ∧
          UMem n H0 T pr dep σ' cov' up' sz' top' qc' ∧ (∀ v ∈ cov', rep' v = v) ∧
          (∀ w, w ∈ cov' ↔ w ∈ ql.take (i + 1) ∧ dF w ≤ k)) := by
      refine r_ifle (fun hle => ?_) (fun hle => ?_)
      · have hd : dF v ≤ k := by
          rw [q35, q24] at hle; exact_mod_cast hle
        refine r_seq (r_copy ?_)
        rw [q33]
        have c2 : Const n H0 k (update τ1 61 (v : ℤ)) :=
          c1.frame (fun a ha => by simp (disch := omega) only [update_of_ne])
        have m2 : UMem n H0 T pr dep (update τ1 61 (v : ℤ)) cov up sz top qc :=
          m1.frame g.sub u.sub (le_trans (m1.len_le u.sub) hTn) hH
            (by simp (disch := omega) only [update_of_ne])
            (fun a h1 _ _ => by simp (disch := omega) only [update_of_ne])
        refine r_mono (cover_spec g c2 u m2 hvT hvc (update_self ..)) ?_
        rintro t σ' ⟨ht, m', f', k'⟩
        obtain ⟨u', _, _, _⟩ := u.cover hvT hvc
        refine ⟨by omega, ?_, ?_, ?_, _, _, _, _, _, _, u', m', ?_, ?_⟩
        · intro a h1 h2 h3'
          by_cases ha : a < 41 ∨ 71 ≤ a
          · rw [f' a ha h2 h3', update_of_ne (by omega)]
          · omega
        · rw [k' 32 (by omega), update_of_ne (by omega)]
        · rw [k' 3 (by omega), update_of_ne (by omega)]
        · intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact update_self ..
          · rw [update_of_ne (fun (e : w = v) => hvc (e ▸ hw))]; exact hrep w hw
        · intro w
          rw [Finset.mem_insert, hcov, htake, List.mem_append, List.mem_singleton]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inr rfl, hd⟩
            · exact ⟨Or.inl h1, h2⟩
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl h1
      · have hd : ¬ dF v ≤ k := by
          rw [q35, q24] at hle; exact_mod_cast hle
        refine r_skip ⟨by omega, fun _ _ _ _ => rfl, rfl, rfl, cov, up, rep, sz, top, qc, u, m1,
          hrep, fun w => ?_⟩
        rw [hcov, htake, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd (h1 ▸ h2) hd
    refine r_seq (r_mono hif ?_)
    rintro t σ' ⟨ht, f', e32', e3', cov', up', rep', sz', top', qc', u', m', hrep', hcov'⟩
    have s32 : σ' 32 = (i : ℤ) := by rw [e32', e1 32 (by omega)]; exact h32
    have s3 : σ' 3 = ((1 : ℕ) : ℤ) := by rw [e3', e1 3 (by omega)]; exact t3
    refine r_addN i 1 s32 s3 (by omega) ?_
    have m'' : UMem n H0 T pr dep (update σ' 32 ((i + 1 : ℕ) : ℤ)) cov' up' sz' top' qc' :=
      m'.frame g.sub u'.sub (le_trans (m'.len_le u'.sub) hTn) hH
        (by rw [update_of_ne (by omega)]) (fun a h1 _ _ => by rw [update_of_ne (by omega)])
    refine ⟨20 * (ql.length - (i + 1)), ⟨?_, i + 1, cov', up', rep', sz', top', qc', by omega,
      update_self .., u', m'', hrep', hcov', le_rfl⟩, by omega⟩
    intro a h1 h2 h3'
    rw [update_of_ne (by omega), f' a h1 h2 h3', e1 a (by omega)]
    exact fτ a h1 h2 h3'
  · rintro t p τ ⟨fτ, i, cov, up, rep, sz, top, qc, hi', h32, u, m, hrep, hcov, hp⟩ hnlt ht
    have t31 : τ 31 = (ql.length : ℤ) := by
      rw [fτ 31 (by omega) (fun v _ => by omega) (by omega)]; exact Q.cnt
    have hi : i = ql.length := by
      rw [h32, t31] at hnlt
      have : ¬ i < ql.length := by exact_mod_cast hnlt
      omega
    refine ⟨by omega, ?_, fun a ha => fτ a (by omega)
      (fun v hv => by have := g.sub v hv; omega) (by omega), cov, up, rep, sz, top, qc, u, m, ?_⟩
    · intro wp a h1 h2 h3 _
      refine fτ a (by omega) (fun v hv => ?_) (by omega)
      have := h2 v hv
      exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
    · rw [fam_id cov rep hrep]
      unfold init
      congr 1
      ext w
      rw [hcov, hi, List.take_length, Finset.mem_filter, hmemT]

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

theorem mem_eadj (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ eadj es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x y v w : ℕ), w ∈ add1 g x y v ↔ (v = x ∧ w = y) ∨ w ∈ g v := by
      intro g x y v w
      unfold add1
      by_cases h : v = x
      · subst h; simp
      · simp [h]
    obtain ⟨a, b⟩ := e
    rw [eadj_snoc]
    unfold addEdge
    rw [step, step, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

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

theorem Hist.congr (h : Hist adj path pr Q0 X Y A Q)
    (e : ∀ R ∈ Q, ∀ v ∈ R, X' v = X v ∧ Y' v = Y v ∧ A' v = A v) :
    Hist adj path pr Q0 X' Y' A' Q := by
  induction h with
  | init => exact .init
  | step Q x y R₁ R₂ _ h1 h2 h3 h4 h5 h6 hrec ih =>
    have hQ : ∀ R ∈ Q, ∀ v ∈ R, X' v = X v ∧ Y' v = Y v ∧ A' v = A v := by
      intro R hR v hv
      obtain ⟨R', hR', hs⟩ := sub_step (P := path x y) hR
      exact e R' hR' v (hs hv)
    refine .step Q x y R₁ R₂ (ih hQ) h1 h2 h3 h4 h5 h6 (fun v hv hn => ?_)
    obtain ⟨r1, r2, r3, r4⟩ := hrec v hv hn
    have := e _ (Finset.mem_insert_self _ _) v (Finset.mem_union_right _ hv)
    refine ⟨this.1.trans r1, this.2.1.trans r2, this.2.2 ▸ r3, this.2.2 ▸ r4⟩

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

theorem dep_card {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ} (h : IsRooted T r pr dep) :
    ∀ v ∈ T, dep v + 1 ≤ T.card := by
  have key : ∀ d, ∀ v ∈ T, dep v = d → d + 1 ≤ (T.filter fun u => dep u ≤ d).card := by
    intro d
    induction d with
    | zero =>
      intro v hv e
      exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, e.le⟩⟩
    | succ d ih =>
      intro v hv e
      have hne : v ≠ r := fun c => by rw [c, h.dep_root] at e; omega
      obtain ⟨p, hp, _, e2⟩ := h.par v hv hne
      have h1 := ih p hp (by omega)
      have h2 : (T.filter fun u => dep u ≤ d) ⊂ T.filter fun u => dep u ≤ d + 1 := by
        refine (Finset.ssubset_iff_of_subset (fun u hu => ?_)).2 ⟨v, ?_, ?_⟩
        · rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨hv, e.le⟩
        · rw [Finset.mem_filter]
          omega
      have := Finset.card_lt_card h2
      omega
  intro v hv
  exact le_trans (key _ v hv rfl) (Finset.card_filter_le _ _)

/-- The subtree of the child `c` of the root `p`. -/
inductive Sub (T : Finset ℕ) (pr : ℕ → ℕ) (c p : ℕ) : ℕ → Prop
  | self : Sub T pr c p c
  | child (v q : ℕ) : v ∈ T → v ≠ c → v ≠ p → pr v = q + 1 → Sub T pr c p q → Sub T pr c p v

theorem flip_root {T : Finset ℕ} {p c : ℕ} {pr dep : ℕ → ℕ} (h : IsRooted T p pr dep)
    (hp0 : pr p = 0) (hc : c ∈ T) (hcp : c ≠ p) (hpc : pr c = p + 1) :
    ∃ pr' dep', IsRooted T c pr' dep' ∧ pr' c = 0 ∧
      ∀ v ∈ T, ∀ w ∈ T, (Link pr' v w ↔ Link pr v w) := by
  classical
  have hpT := h.root_mem
  refine ⟨update (update pr c 0) p (c + 1),
    fun v => if Sub T pr c p v then dep v - 1 else dep v + 1, ?_, ?_, ?_⟩
  · have prc : update (update pr c 0) p (c + 1) c = 0 := by
      rw [update_of_ne hcp, update_self]
    have prp : update (update pr c 0) p (c + 1) p = c + 1 := update_self ..
    have pro : ∀ v, v ≠ c → v ≠ p → update (update pr c 0) p (c + 1) v = pr v := fun v h1 h2 => by
      rw [update_of_ne h2, update_of_ne h1]
    have dc : dep c = 1 := by
      obtain ⟨q, _, e1, e2⟩ := h.par c hc hcp
      have : q = p := by omega
      rw [e2, this, h.dep_root]
    have sp : ¬ Sub T pr c p p := by
      intro s
      cases s with
      | self => exact hcp rfl
      | child _ _ _ _ h3 => exact h3 rfl
    have sd : ∀ v, Sub T pr c p v → 1 ≤ dep v := by
      intro v s
      cases s with
      | self => omega
      | child _ q h1 _ h3 =>
        obtain ⟨_, _, _, e2⟩ := h.par v h1 h3
        omega
    refine ⟨hc, ?_, Or.inl prc, fun v hv hvc => ?_⟩
    · show (if Sub T pr c p c then dep c - 1 else dep c + 1) = 0
      rw [if_pos .self, dc]
    · by_cases hvp : v = p
      · refine ⟨c, hc, by rw [hvp]; exact prp, ?_⟩
        show (if Sub T pr c p v then dep v - 1 else dep v + 1)
          = (if Sub T pr c p c then dep c - 1 else dep c + 1) + 1
        rw [hvp, if_neg sp, if_pos .self, dc, h.dep_root]
      · obtain ⟨q, hq, e1, e2⟩ := h.par v hv hvp
        refine ⟨q, hq, (pro v hvc hvp).trans e1, ?_⟩
        have iff : Sub T pr c p v ↔ Sub T pr c p q := by
          constructor
          · intro s
            cases s with
            | self => exact absurd rfl hvc
            | child _ q' _ _ _ h4 s =>
              have : q' = q := by omega
              exact this ▸ s
          · exact fun s => .child v q hv hvc hvp e1 s
        show (if Sub T pr c p v then dep v - 1 else dep v + 1)
          = (if Sub T pr c p q then dep q - 1 else dep q + 1) + 1
        by_cases s : Sub T pr c p q
        · rw [if_pos (iff.2 s), if_pos s]
          have := sd q s
          omega
        · rw [if_neg (mt iff.1 s), if_neg s]
          omega
  · rw [update_of_ne hcp, update_self]
  · intro v hv w hw
    have key : ∀ a ∈ T, ∀ b ∈ T,
        (update (update pr c 0) p (c + 1) a = b + 1 ∨ update (update pr c 0) p (c + 1) b = a + 1)
          ↔ (pr a = b + 1 ∨ pr b = a + 1) := by
      intro a _ b _
      simp only [update_apply]
      by_cases a1 : a = p <;> by_cases a2 : a = c <;> by_cases b1 : b = p <;>
        by_cases b2 : b = c <;> simp_all <;> omega
    exact key w hw v hv

theorem reroot {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ} (h : IsRooted T r pr dep)
    (h0 : pr r = 0) : ∀ r' ∈ T, ∃ pr' dep', IsRooted T r' pr' dep' ∧ pr' r' = 0 ∧
      ∀ v ∈ T, ∀ w ∈ T, (Link pr' v w ↔ Link pr v w) := by
  have key : ∀ d, ∀ r' ∈ T, dep r' = d → ∃ pr' dep', IsRooted T r' pr' dep' ∧ pr' r' = 0 ∧
      ∀ v ∈ T, ∀ w ∈ T, (Link pr' v w ↔ Link pr v w) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro r' hr' ed
      by_cases e : r' = r
      · exact ⟨pr, dep, e ▸ h, e ▸ h0, fun _ _ _ _ => Iff.rfl⟩
      · obtain ⟨p, hp, e1, e2⟩ := h.par r' hr' e
        obtain ⟨pr1, dep1, h1, z1, l1⟩ := ih (dep p) (by omega) p hp rfl
        have hne : r' ≠ p := fun c => by rw [c] at e2; omega
        have : Link pr1 r' p := (l1 r' hr' p hp).2 (Or.inr e1)
        have hpc : pr1 r' = p + 1 := by
          rcases this with c | c
          · omega
          · exact c
        obtain ⟨pr2, dep2, h2, z2, l2⟩ := flip_root h1 z1 hr' hne hpc
        exact ⟨pr2, dep2, h2, z2, fun v hv w hw => (l2 v hv w hw).trans (l1 v hv w hw)⟩
  exact fun r' hr' => key _ r' hr' rfl

/-- In a rooted tree, connectedness of a node set only depends on the links. -/
theorem conn_iff_links {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ} (h : IsRooted T r pr dep)
    (h0 : pr r = 0) (hS : S ⊆ T) :
    Conn pr S ↔ S.Nonempty ∧
      ((S ×ˢ S).filter fun x => Link pr x.1 x.2).card + 2 = 2 * S.card := by
  classical
  let C := S.filter fun v => ∃ q ∈ S, pr v = q + 1
  have hpar : ∀ v ∈ C, v ∈ S ∧ pr v - 1 ∈ S ∧ pr v = (pr v - 1) + 1 ∧
      dep v = dep (pr v - 1) + 1 := by
    intro v hv
    obtain ⟨hvS, q, hq, e⟩ := Finset.mem_filter.1 hv
    have eq : pr v - 1 = q := by omega
    have hne : v ≠ r := fun c => by rw [c, h0] at e; omega
    obtain ⟨p, _, e1, e2⟩ := h.par v (hS hvS) hne
    have : p = q := by omega
    rw [eq]
    exact ⟨hvS, hq, e, this ▸ e2⟩
  have hcard : ((S ×ˢ S).filter fun x => Link pr x.1 x.2).card = 2 * C.card := by
    have e : (S ×ˢ S).filter (fun x => Link pr x.1 x.2)
        = C.image (fun v => (pr v - 1, v)) ∪ C.image (fun v => (v, pr v - 1)) := by
      ext ⟨a, b⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Finset.mem_image]
      simp only [Prod.mk.injEq]
      unfold Link
      constructor
      · rintro ⟨⟨ha, hb⟩, c | c⟩
        · refine Or.inl ⟨b, Finset.mem_filter.2 ⟨hb, a, ha, c⟩, by omega, rfl⟩
        · refine Or.inr ⟨a, Finset.mem_filter.2 ⟨ha, b, hb, c⟩, rfl, by omega⟩
      · rintro (⟨v, hv, e1, e2⟩ | ⟨v, hv, e1, e2⟩)
        · obtain ⟨x, y, z, _⟩ := hpar v hv
          rw [← e1, ← e2]
          exact ⟨⟨y, x⟩, Or.inl z⟩
        · obtain ⟨x, y, z, _⟩ := hpar v hv
          rw [← e1, ← e2]
          exact ⟨⟨x, y⟩, Or.inr z⟩
    rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
      Finset.card_image_of_injective]
    · omega
    · exact fun a b e => congrArg Prod.fst e
    · exact fun a b e => congrArg Prod.snd e
    · rw [Finset.disjoint_left]
      rintro x hx hy
      obtain ⟨v, hv, ev⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, ew⟩ := Finset.mem_image.1 hy
      rw [← ev, Prod.mk.injEq] at ew
      obtain ⟨_, _, _, dv⟩ := hpar v hv
      obtain ⟨_, _, _, dw⟩ := hpar w hw
      obtain ⟨e1, e2⟩ := ew
      rw [e2] at dw
      rw [e1] at dw
      omega
  rw [hcard]
  have hmin : S.Nonempty → ∃ m ∈ S, m ∉ C := by
    intro ne
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S dep ne
    refine ⟨m, hm, fun c => ?_⟩
    obtain ⟨_, y, _, d⟩ := hpar m c
    have := hmin _ y
    omega
  have hCS : C ⊆ S := Finset.filter_subset _ _
  constructor
  · rintro ⟨t, ht, ha⟩
    have ne : S.Nonempty := ⟨t, ht⟩
    obtain ⟨m, hm, hmC⟩ := hmin ne
    have mt : m = t := by
      by_contra c
      obtain ⟨p, hp, e⟩ := ha m hm c
      exact hmC (Finset.mem_filter.2 ⟨hm, p, hp, e⟩)
    have e : C = S.erase t := by
      ext v
      rw [Finset.mem_erase]
      constructor
      · exact fun hv => ⟨fun c => hmC (mt ▸ c ▸ hv), hCS hv⟩
      · rintro ⟨hne, hv⟩
        exact Finset.mem_filter.2 ⟨hv, ha v hv hne⟩
    have h1 := Finset.card_erase_of_mem ht
    have h2 := Finset.card_pos.2 ne
    exact ⟨ne, by rw [e, h1]; omega⟩
  · rintro ⟨ne, hc⟩
    have h1 : (S \ C).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hCS
      omega
    obtain ⟨t, et⟩ := Finset.card_eq_one.1 h1
    have htS : t ∈ S := (Finset.mem_sdiff.1 (et ▸ Finset.mem_singleton_self t)).1
    refine ⟨t, htS, fun v hv hne => ?_⟩
    have : v ∈ C := by
      by_contra c
      have : v ∈ S \ C := Finset.mem_sdiff.2 ⟨hv, c⟩
      rw [et, Finset.mem_singleton] at this
      exact hne this
    exact (Finset.mem_filter.1 this).2

theorem pathFun_links {T : Finset ℕ} {r r' : ℕ} {pr dep pr' dep' : ℕ → ℕ}
    {path : ℕ → ℕ → Finset ℕ} (h : IsRooted T r pr dep) (h0 : pr r = 0)
    (h' : IsRooted T r' pr' dep') (h0' : pr' r' = 0)
    (l : ∀ v ∈ T, ∀ w ∈ T, (Link pr' v w ↔ Link pr v w)) (P : IsPathFun T pr path) :
    IsPathFun T pr' path := by
  have key : ∀ S ⊆ T, (Conn pr' S ↔ Conn pr S) := by
    intro S hS
    rw [conn_iff_links h' h0' hS, conn_iff_links h h0 hS]
    have : (S ×ˢ S).filter (fun x => Link pr' x.1 x.2)
        = (S ×ˢ S).filter (fun x => Link pr x.1 x.2) := by
      refine Finset.filter_congr (fun x hx => ?_)
      rw [Finset.mem_product] at hx
      exact l _ (hS hx.1) _ (hS hx.2)
    rw [this]
  refine ⟨fun x hx y hy => ?_, P.left, P.right, P.sub, fun S hS hc x hx y hy => ?_⟩
  · exact (key _ (P.sub x hx y hy)).2 (P.conn x hx y hy)
  · exact P.min S hS ((key S hS).1 hc) x hx y hy

theorem hist_links {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ} {pr pr' : ℕ → ℕ}
    {T : Finset ℕ} {s : ℕ → Prop} [DecidablePred s] {X Y A : ℕ → ℕ} {Q : Finset (Finset ℕ)}
    (hP : ∀ x ∈ T, ∀ y ∈ T, path x y ⊆ T)
    (l : ∀ v ∈ T, ∀ w ∈ T, Link pr' v w → Link pr v w)
    (h : Hist adj path pr' (MinDegST.Reg.init T s) X Y A Q) :
    Hist adj path pr (MinDegST.Reg.init T s) X Y A Q ∧ ∀ R ∈ Q, R ⊆ T := by
  induction h with
  | init =>
    refine ⟨.init, fun R hR => ?_⟩
    unfold MinDegST.Reg.init at hR
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
    simpa using (Finset.mem_filter.1 ha).1
  | step Q x y R₁ R₂ _ h1 h2 h12 hx hy hadj hrec ih =>
    obtain ⟨ih, sub⟩ := ih
    have hxT := sub _ h1 hx
    have hyT := sub _ h2 hy
    have hPT := hP x hxT y hyT
    refine ⟨.step Q x y R₁ R₂ ih h1 h2 h12 hx hy hadj (fun v hv hn => ?_), fun R hR => ?_⟩
    · obtain ⟨a, b, c, d⟩ := hrec v hv hn
      refine ⟨a, b, c, ?_⟩
      have : Link pr (A v) v := l _ (hPT c) _ (hPT hv) d
      exact this
    · rcases Finset.mem_insert.1 hR with rfl | hR
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · obtain ⟨R', hR', h'⟩ := Finset.mem_biUnion.1 hv
          exact sub R' (Finset.mem_filter.1 hR').1 h'
        · exact hPT hv
      · exact sub R (Finset.mem_filter.1 hR).1

/-- The component of the vertex `i`, rooted at `i`. -/
theorem comp_rooting {n k : ℕ} {es fs : List (ℕ × ℕ)} {Cmp : ℕ → Finset ℕ} {root pr dep : ℕ → ℕ}
    {path : ℕ → ℕ → Finset ℕ} (D : Data n k es fs Cmp root pr dep path) {i : ℕ} (hi : i < n) :
    ∃ pr' dep' : ℕ → ℕ, IsRooted (Cmp i) i pr' dep' ∧ pr' i = 0 ∧ IsPathFun (Cmp i) pr' path ∧
      (∀ v ∈ Cmp i, pr' v ≤ n) ∧ (∀ v ∈ Cmp i, dep' v ≤ n) ∧
      (∀ v ∈ Cmp i, ∀ w, w ∈ eadj fs v ↔ (w ∈ Cmp i ∧ pr' w = v + 1) ∨ pr' v = w + 1) ∧
      (∀ v ∈ Cmp i, ∀ w ∈ Cmp i, Link pr' v w → Link pr v w) := by
  have h := D.tree i hi
  have h0 := D.pr_root i hi
  obtain ⟨pr', dep', h', z, l⟩ := reroot h h0 i (D.self i hi)
  have hTn : (Cmp i).card ≤ n := by
    have : Cmp i ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (D.cmp_lt i hi v hv)
    simpa using Finset.card_le_card this
  have parT : ∀ (r : ℕ) (pr dep : ℕ → ℕ), IsRooted (Cmp i) r pr dep → pr r = 0 →
      ∀ v ∈ Cmp i, ∀ w, pr v = w + 1 → w ∈ Cmp i := by
    intro r pr dep h h0 v hv w e
    have hne : v ≠ r := fun c => by rw [c, h0] at e; omega
    obtain ⟨p, hp, e1, _⟩ := h.par v hv hne
    have : w = p := by omega
    exact this ▸ hp
  refine ⟨pr', dep', h', z, pathFun_links h h0 h' z l (D.pfun i hi), fun v hv => ?_,
    fun v hv => ?_, fun v hv w => ?_, fun v hv w hw => (l v hv w hw).1⟩
  · rcases Nat.eq_zero_or_pos (pr' v) with e | e
    · omega
    · have := parT i pr' dep' h' z v hv (pr' v - 1) (by omega)
      have := D.cmp_lt i hi _ this
      omega
  · have := dep_card h' v hv
    omega
  · have hv' := D.cmp_lt i hi v hv
    have ec : Cmp v = Cmp i := (D.cmp_eq i hi v hv).1
    rw [D.fl_mem v hv' w, ec]
    have key : ∀ (r : ℕ) (pr dep : ℕ → ℕ), IsRooted (Cmp i) r pr dep → pr r = 0 →
        (((w ∈ Cmp i ∧ pr w = v + 1) ∨ pr v = w + 1) ↔ w ∈ Cmp i ∧ Link pr v w) := by
      intro r pr dep h h0
      unfold Link
      constructor
      · rintro (⟨a, b⟩ | b)
        · exact ⟨a, Or.inl b⟩
        · exact ⟨parT r pr dep h h0 v hv w b, Or.inr b⟩
      · rintro ⟨a, b | b⟩
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr b
    rw [key _ pr dep h h0, key _ pr' dep' h' z]
    exact and_congr_right (fun hw => (l v hv w hw).symm)

end MinDegST.F13
end

section
/-! The loop running the region procedure with records on every component of the forest. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem Keep.refl (n H0 W : ℕ) (σ : Regs) : Keep n H0 W σ σ := fun _ _ _ _ => rfl

theorem Keep.trans {n H0 W : ℕ} {σ σ₁ σ₂ : Regs} (h1 : Keep n H0 W σ σ₁)
    (h2 : Keep n H0 W σ₁ σ₂) : Keep n H0 W σ σ₂ :=
  fun a x y z => (h2 a x y z).trans (h1 a x y z)

theorem Glob.keep {n k H0 W : ℕ} {es fs : List (ℕ × ℕ)} {σ σ' : Regs}
    (h : Glob n k H0 W es fs σ) (e : Keep n H0 W σ σ') (hH : 256 ≤ H0)
    (hW : H0 + 15 * n + 8 ≤ W) : Glob n k H0 W es fs σ' := by
  have er : ∀ a, (a < 20 ∨ a = 24 ∨ (100 ≤ a ∧ a ≤ 102)) → σ' a = σ a := fun a ha =>
    e a (by omega) (by omega) (by omega)
  have eh : ∀ a, H0 ≤ a → a < H0 + 3 * n → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega)
  have em : ∀ a, H0 + 15 * n + 8 ≤ a → a < W → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega)
  refine
    { cn := h.cn.frame (fun a ha => er a (by omega))
      g := fun v hv => ?_
      f := fun v hv => ?_
      d := fun v hv => ?_
      r100 := by rw [er 100 (by omega)]; exact h.r100
      r101 := by rw [er 101 (by omega)]; exact h.r101
      r102 := by rw [er 102 (by omega)]; exact h.r102 }
  · rw [eh _ (by omega) (by omega)]
    exact (h.g v hv).mono le_rfl em
  · rw [eh _ (by omega) (by omega)]
    exact (h.f v hv).mono le_rfl em
  · rw [eh _ (by omega) (by omega)]
    exact h.d v hv

theorem init_slk (T : Finset ℕ) (k : ℕ) (fs : List (ℕ × ℕ)) :
    MinDegST.Reg.init T (fun v => (eadj fs v).length ≤ k) = MinDegST.Reg.init T (slk k fs) := by
  unfold MinDegST.Reg.init
  congr 1

theorem mem_fam {cov : Finset ℕ} {rep : ℕ → ℕ} {v : ℕ} :
    (∃ R ∈ fam cov rep, v ∈ R) ↔ v ∈ cov := by
  unfold fam
  constructor
  · rintro ⟨R, hR, hv⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hR
    unfold cls at hv
    exact (Finset.mem_filter.1 hv).1
  · intro hv
    refine ⟨cls cov rep v, Finset.mem_image_of_mem _ hv, ?_⟩
    unfold cls
    exact Finset.mem_filter.2 ⟨hv, rfl⟩

section
variable {V n k H0 W : ℕ} {es fs : List (ℕ × ℕ)} {Cmp : ℕ → Finset ℕ} {root pr dep : ℕ → ℕ}
variable {path : ℕ → ℕ → Finset ℕ}

theorem comp_spec (D : Data n k es fs Cmp root pr dep path) (Z : Sizes V n H0 W es fs)
    {σ : Regs} {j i : ℕ} {st : ℕ → ℕ} {QC : ℕ → Finset (Finset ℕ)}
    (I : Inv V n k H0 W es fs Cmp pr path σ j st QC) (hi : i < n) (hsti : st i = 0)
    (hj : j < n) (h130 : σ 130 = (i : ℤ)) (h131 : σ 131 = (j : ℤ)) :
    Runs V compBody σ (fun t σ' => t ≤ ∑ v ∈ Cmp i, wt n es fs v ∧ Keep n H0 W σ σ' ∧
      σ' 130 = (i : ℤ) ∧ σ' 131 = ((j + 1 : ℕ) : ℤ) ∧ (∀ v ∈ Cmp i, st v = 0) ∧
      ∃ QC', Inv V n k H0 W es fs Cmp pr path σ' (j + 1)
        (fun v => if v ∈ Cmp i then j + 1 else st v) QC') := by
  have hH := Z.base
  have hlo := Z.lo
  have hhiV := Z.hiV
  have hhi := Z.hi
  have hkV := Z.kV
  have hkn := D.k_lt
  obtain ⟨T, hTdef⟩ : ∃ T, T = Cmp i := ⟨_, rfl⟩
  have hT : ∀ v ∈ T, v < n := fun v hv => D.cmp_lt i hi v (hTdef ▸ hv)
  have hTn : T.card ≤ n := by
    have : T ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (hT v hv)
    simpa using Finset.card_le_card this
  have hiT : i ∈ T := hTdef ▸ D.self i hi
  have hceq : ∀ v ∈ T, Cmp v = T := fun v hv => by
    rw [(D.cmp_eq i hi v (hTdef ▸ hv)).1, hTdef]
  have hst0 : ∀ v ∈ T, st v = 0 := by
    intro v hv
    by_contra c
    have hv' := hT v hv
    have := (I.closed v hv' c i hi).2 (by rw [hceq v hv]; exact hiT)
    omega
  obtain ⟨pr', dep', hrooted, hroot0, hpath', hprle, hdeple, hfl, hlink⟩ := comp_rooting D hi
  rw [← hTdef] at hrooted hpath' hprle hdeple hfl hlink
  have G := I.glob
  have h3 := G.cn.r3
  unfold compBody
  refine r_seq (r_addN j 1 h131 h3 (by omega) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update (update (update (update σ 131 ((j + 1 : ℕ) : ℤ))
      20 ((j + 1 : ℕ) : ℤ)) 25 (i : ℤ)) 26 0 := ⟨_, rfl⟩
  have e0 : update (update (update (update σ 131 ((j + 1 : ℕ) : ℤ)) 20
      (update σ 131 ((j + 1 : ℕ) : ℤ) 131)) 25
      (update (update σ 131 ((j + 1 : ℕ) : ℤ)) 20 (update σ 131 ((j + 1 : ℕ) : ℤ) 131) 130))
      26 0 = σ1 := by
    rw [hσ1]
    simp (disch := omega) only [update_of_ne, update_self, h130]
  rw [e0]
  have e1 : ∀ a, a ≠ 131 → a ≠ 20 → a ≠ 25 → a ≠ 26 → σ1 a = σ a := by
    intro a a1 a2 a3 a4
    rw [hσ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4]
  have q20 : σ1 20 = ((j + 1 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q25 : σ1 25 = (i : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q26 : σ1 26 = (pr' i : ℤ) := by
    rw [hroot0, hσ1, update_self]; simp
  have q130 : σ1 130 = (i : ℤ) := by
    rw [e1 130 (by omega) (by omega) (by omega) (by omega)]; exact h130
  have q131 : σ1 131 = ((j + 1 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have keep1 : Keep n H0 W σ σ1 := fun a a1 _ _ => e1 a (by omega) (by omega) (by omega) (by omega)
  have G1 := G.keep keep1 hH hlo
  have eh1 : ∀ a, 128 ≤ a → a ≠ 131 → σ1 a = σ a := fun a a1 a2 =>
    e1 a a2 (by omega) (by omega) (by omega)
  have S : Stat n H0 k (j + 1) (H0 + 15 * n + 8) W T (eadj es) (eadj fs)
      (fun v => (eadj fs v).length) σ1 :=
    ⟨G1.cn, q20, fun v hv => G1.g v (hT v hv), fun v hv => G1.f v (hT v hv),
      fun v hv => G1.d v (hT v hv)⟩
  have hadj_lt : ∀ v w, w ∈ eadj es v → w < n := by
    intro v w hw
    rcases (mem_eadj es v w).1 hw with e | e
    · exact (D.es_lt _ e).2
    · exact (D.es_lt _ e).1
  have hfl_lt : ∀ v w, w ∈ eadj fs v → w < n := by
    intro v w hw
    rcases (mem_eadj fs v w).1 hw with e | e
    · exact (D.fs_lt _ e).2
    · exact (D.fs_lt _ e).1
  have M : Mol n H0 V k (j + 1) (H0 + 15 * n + 8) W T i pr' dep' (eadj es) (eadj fs)
      (fun v => (eadj fs v).length) path := by
    refine ⟨⟨by omega, hhiV, hT, hrooted, hprle, hdeple⟩, hpath', le_rfl, by omega, by omega,
      by omega, fun v _ => ?_, fun v _ w hw => hadj_lt v w hw, fun v _ w _ ha => ?_,
      fun v hv => D.fl_nodup v (hT v hv), hfl, fun v _ w hw => hfl_lt v w hw⟩
    · exact le_trans (eadj_length_le fs v) Z.deg
    · rw [mem_eadj] at ha ⊢
      exact ha.symm
  refine r_seq (r_mono (bfs_spec M S q25 q26) ?_)
  rintro t5 σ5 ⟨ht5, f5, ql, Q5, hql⟩
  have S5 := f5.stat S hT (by omega) le_rfl
  have hup5 : ∀ v ∈ T, σ5 (H0 + 6 * n + v) = 0 := by
    intro v hv
    have := hT v hv
    rw [f5 _ (by omega) (fun w hw => by have := hT w hw; omega) (by omega),
      eh1 _ (by omega) (by omega)]
    exact I.fresh v this (hst0 v hv)
  refine r_seq (r_mono (initCov_spec M S5 Q5 hql hup5) ?_)
  rintro t6 σ6 ⟨ht6, f6, g6, cov, up, rep, sz, top, qc, uf, um, hfam⟩
  have f6' := f6 (H0 + 13 * n)
  have S6 := f6'.stat S5 hT hTn (by omega) le_rfl le_rfl (by omega)
  -- cells kept by the search and the initial regions
  have k6 : ∀ a, (a < 20 ∨ a = 24 ∨ 90 ≤ a) → (a < H0 + 3 * n ∨ H0 + 15 * n ≤ a) → σ6 a = σ1 a := by
    intro a ha ha'
    have b1 : σ6 a = σ5 a := by
      refine f6' a (by omega) (fun v hv => ?_) (by omega) (by omega)
      have := hT v hv
      omega
    have b2 : σ5 a = σ1 a := by
      refine f5 a (by omega) (fun v hv => ?_) (by omega)
      have := hT v hv
      omega
    rw [b1, b2]
  have c6 : ∀ v < n, v ∉ T → σ6 (H0 + 6 * n + v) = σ (H0 + 6 * n + v) := by
    intro v hv hvT
    have ne : ∀ w ∈ T, w < n ∧ v ≠ w := fun w hw => ⟨hT w hw, fun c => hvT (c ▸ hw)⟩
    have b1 : σ6 (H0 + 6 * n + v) = σ5 (H0 + 6 * n + v) := by
      refine f6' _ (by omega) (fun w hw => ?_) (by omega) (by omega)
      have := ne w hw
      omega
    have b2 : σ5 (H0 + 6 * n + v) = σ1 (H0 + 6 * n + v) := by
      refine f5 _ (by omega) (fun w hw => ?_) (by omega)
      have := ne w hw
      omega
    rw [b1, b2, eh1 _ (by omega) (by omega)]
  have st5 : ∀ v < n, σ5 (H0 + 3 * n + v)
      = (((if v ∈ T then j + 1 else st v) : ℕ) : ℤ) := by
    intro v hv
    by_cases hvT : v ∈ T
    · rw [if_pos hvT]
      exact Q5.st v (List.mem_toFinset.1 (hql.symm ▸ hvT))
    · rw [if_neg hvT]
      have b : σ5 (H0 + 3 * n + v) = σ1 (H0 + 3 * n + v) := by
        refine f5 _ (by omega) (fun w hw => ?_) (by omega)
        have := hT w hw
        have : v ≠ w := fun c => hvT (c ▸ hw)
        omega
      rw [b, eh1 _ (by omega) (by omega)]
      exact I.stm v hv
  have st6 : ∀ v < n, σ6 (H0 + 3 * n + v)
      = (((if v ∈ T then j + 1 else st v) : ℕ) : ℤ) := by
    intro v hv
    rw [g6 _ (Or.inl ⟨by omega, by omega⟩)]
    exact st5 v hv
  have stamp : ∀ v < n, (σ6 (H0 + 3 * n + v) = ((j + 1 : ℕ) : ℤ) ↔ v ∈ T) := by
    intro v hv
    rw [st6 v hv, Nat.cast_inj]
    by_cases hvT : v ∈ T
    · rw [if_pos hvT]
      exact ⟨fun _ => hvT, fun _ => rfl⟩
    · rw [if_neg hvT]
      have := I.stle v hv
      exact ⟨fun c => absurd c (by omega), fun c => absurd c hvT⟩
  have wr6 : WReg n H0 V W σ6 := by
    refine ⟨hlo, hhi, ?_, ?_, ?_⟩
    · rw [k6 100 (by omega) (by omega)]; exact G1.r100
    · rw [k6 101 (by omega) (by omega)]; exact G1.r101
    · rw [k6 102 (by omega) (by omega)]; exact G1.r102
  have W6 : ∀ a, W ≤ a → a < W + 3 * n → σ6 a = σ a := by
    intro a a1 a2
    rw [k6 a (by omega) (by omega), eh1 a (by omega) (by omega)]
  have P0 : PState n H0 T pr' dep' (eadj es) path
      (MinDegST.Reg.init T (fun v => (eadj fs v).length ≤ k)) σ6 cov up rep sz top qc :=
    ⟨uf, um, hfam ▸ .refl⟩
  have hist0 : HistM (eadj es) path pr' (MinDegST.Reg.init T (fun v => (eadj fs v).length ≤ k))
      n W σ6 cov rep :=
    ⟨hfam ▸ .init, fun a a1 a2 => by rw [W6 a a1 a2]; exact I.nn a a1 a2⟩
  refine r_mono (rprocess_spec (W := W) le_rfl M S6 stamp P0 wr6 hist0) ?_
  rintro t7 σ7 ⟨ht7, f7, cov', up', rep', sz', top', qc', P', hout, hist7⟩
  have k7 : ∀ a, (a < 20 ∨ a = 24 ∨ (90 ≤ a ∧ a ≠ 103)) → (a < H0 + 3 * n ∨ H0 + 15 * n ≤ a) →
      (a < W ∨ W + 3 * n ≤ a) → σ7 a = σ1 a := by
    intro a ha ha' ha''
    have b : σ7 a = σ6 a := by
      refine f7 a (by omega) (by omega) (fun v hv => ?_) (by omega) (fun v hv => ?_)
      · have := hT v hv; omega
      · have := hT v hv; omega
    rw [b, k6 a (by omega) ha']
  have keep7 : Keep n H0 W σ σ7 := by
    intro a a1 a2 a3
    rw [k7 a (by omega) a2 a3, e1 a (by omega) (by omega) (by omega) (by omega)]
  have r130 : σ7 130 = (i : ℤ) := by
    rw [k7 130 (by omega) (by omega) (by omega)]; exact q130
  have r131 : σ7 131 = ((j + 1 : ℕ) : ℤ) := by
    rw [k7 131 (by omega) (by omega) (by omega)]; exact q131
  have st7 : ∀ v < n, σ7 (H0 + 3 * n + v)
      = (((if v ∈ T then j + 1 else st v) : ℕ) : ℤ) := by
    intro v hv
    have b : σ7 (H0 + 3 * n + v) = σ6 (H0 + 3 * n + v) := by
      refine f7 _ (by omega) (by omega) (fun w hw => ?_) (by omega) (fun w hw => ?_)
      · have := hT w hw; omega
      · have := hT w hw; omega
    rw [b]
    exact st6 v hv
  have c7 : ∀ v < n, v ∉ T → σ7 (H0 + 6 * n + v) = σ (H0 + 6 * n + v) := by
    intro v hv hvT
    have ne : ∀ w ∈ T, w < n ∧ v ≠ w := fun w hw => ⟨hT w hw, fun c => hvT (c ▸ hw)⟩
    have b : σ7 (H0 + 6 * n + v) = σ6 (H0 + 6 * n + v) := by
      refine f7 _ (by omega) (by omega) (fun w hw => ?_) (by omega) (fun w hw => ?_)
      · have := ne w hw; omega
      · have := ne w hw; omega
    rw [b]
    exact c6 v hv hvT
  have rec7 : ∀ v < n, v ∉ T → rd σ7 W v = rd σ W v ∧ rd σ7 (W + n) v = rd σ (W + n) v ∧
      rd σ7 (W + 2 * n) v = rd σ (W + 2 * n) v := by
    intro v hv hvT
    have ne : ∀ w ∈ T, w < n ∧ v ≠ w := fun w hw => ⟨hT w hw, fun c => hvT (c ▸ hw)⟩
    have b : ∀ a, (a = W + v ∨ a = W + n + v ∨ a = W + 2 * n + v) → σ7 a = σ a := by
      intro a ha
      have b : σ7 a = σ6 a := by
        refine f7 a (by omega) (by omega) (fun w hw => ?_) (by omega) (fun w hw => ?_)
        · have := ne w hw; omega
        · have := ne w hw; omega
      rw [b]
      exact W6 a (by omega) (by omega)
    unfold rd
    rw [b _ (Or.inl rfl), b _ (Or.inr (Or.inl rfl)), b _ (Or.inr (Or.inr rfl))]
    exact ⟨rfl, rfl, rfl⟩
  have htime : t5 + t6 + t7 + 4 ≤ ∑ v ∈ T, wt n es fs v := by
    have s1 : ∑ v ∈ T, wt n es fs v = (∑ v ∈ T, (25 * (eadj fs v).length + 20)) +
        (∑ v ∈ T, pw n (eadj es) v) + T.card * (2 * mc n) + T.card * 80 := by
      have e : ∑ v ∈ T, wt n es fs v = (∑ v ∈ T, (25 * (eadj fs v).length + 20)) +
          (∑ v ∈ T, pw n (eadj es) v) + (∑ _v ∈ T, 2 * mc n) + ∑ _v ∈ T, 80 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        unfold wt
        omega
      rw [e, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have s2 : T.card * (2 * mc n) = 2 * (T.card * mc n) := by ring
    have s3 : 2 * T.card * mc n = 2 * (T.card * mc n) := by ring
    rw [s2] at s1
    rw [s3] at ht7
    have : 1 ≤ T.card := Finset.card_pos.2 ⟨i, hiT⟩
    omega
  have new : ∀ v ∈ T,
      Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (fam cov' rep') ∧
      Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) (rd σ7 W) (rd σ7 (W + n))
        (rd σ7 (W + 2 * n)) (fam cov' rep') ∧
      0 ≤ σ7 (H0 + 6 * n + v) ∧ (σ7 (H0 + 6 * n + v) ≠ 0 ↔ ∃ R ∈ fam cov' rep', v ∈ R) := by
    intro v hv
    rw [hceq v hv, ← init_slk]
    refine ⟨hout, (hist_links (fun x hx y hy => hpath'.sub x hx y hy) hlink hist7.1).1,
      by rw [P'.mem.up_mem v hv]; split <;> omega, ?_⟩
    rw [mem_fam, P'.mem.up_mem v hv]
    by_cases c : v ∈ cov'
    · rw [if_pos c]
      exact ⟨fun _ => c, fun _ => by omega⟩
    · rw [if_neg c]
      exact ⟨fun h => absurd rfl h, fun h => absurd h c⟩
  refine ⟨by rw [← hTdef]; omega, keep7, r130, r131, hTdef ▸ hst0,
    fun v => if v ∈ T then fam cov' rep' else QC v, ?_⟩
  rw [← hTdef]
  refine ⟨G.keep keep7 hH hlo, st7, fun v hv => ?_, fun v hv hne u hu => ?_, fun v hv h0 => ?_,
    fun v hv hne => ?_, hist7.2⟩
  · show (if v ∈ T then j + 1 else st v) ≤ j + 1
    have := I.stle v hv
    split <;> omega
  · show (if u ∈ T then j + 1 else st u) = (if v ∈ T then j + 1 else st v) ↔ u ∈ Cmp v
    have hne' : (if v ∈ T then j + 1 else st v) ≠ 0 := hne
    have hule := I.stle u hu
    have hvle := I.stle v hv
    by_cases hvT : v ∈ T
    · rw [if_pos hvT, hceq v hvT]
      by_cases huT : u ∈ T
      · rw [if_pos huT]; exact ⟨fun _ => huT, fun _ => rfl⟩
      · rw [if_neg huT]
        exact ⟨fun c => absurd c (by omega), fun c => absurd c huT⟩
    · rw [if_neg hvT] at hne' ⊢
      by_cases huT : u ∈ T
      · rw [if_pos huT]
        refine ⟨fun c => absurd c (by omega), fun c => ?_⟩
        have e1 : Cmp u = Cmp v := (D.cmp_eq v hv u c).1
        rw [hceq u huT] at e1
        exact absurd (e1 ▸ D.self v hv) hvT
      · rw [if_neg huT]
        exact I.closed v hv hne' u hu
  · have h0' : (if v ∈ T then j + 1 else st v) = 0 := h0
    by_cases hvT : v ∈ T
    · rw [if_pos hvT] at h0'; omega
    · rw [if_neg hvT] at h0'
      rw [c7 v hv hvT]
      exact I.fresh v hv h0'
  · have hne' : (if v ∈ T then j + 1 else st v) ≠ 0 := hne
    show Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs))
        (if v ∈ T then fam cov' rep' else QC v) ∧
      Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) (rd σ7 W) (rd σ7 (W + n))
        (rd σ7 (W + 2 * n)) (if v ∈ T then fam cov' rep' else QC v) ∧
      (∀ u ∈ Cmp v, (if u ∈ T then fam cov' rep' else QC u)
        = (if v ∈ T then fam cov' rep' else QC v)) ∧
      0 ≤ σ7 (H0 + 6 * n + v) ∧ (σ7 (H0 + 6 * n + v) ≠ 0 ↔ ∃ R ∈ (if v ∈ T then fam cov' rep' else QC v), v ∈ R)
    by_cases hvT : v ∈ T
    · obtain ⟨a, b, c⟩ := new v hvT
      simp only [if_pos hvT]
      refine ⟨a, b, fun u hu => ?_, c⟩
      rw [hceq v hvT] at hu
      rw [if_pos hu]
    · rw [if_neg hvT] at hne'
      obtain ⟨a, b, c, d⟩ := I.res v hv hne'
      have apart : ∀ u ∈ Cmp v, u ∉ T := by
        intro u hu huT
        have e1 : Cmp u = Cmp v := (D.cmp_eq v hv u hu).1
        rw [hceq u huT] at e1
        exact hvT (e1 ▸ D.self v hv)
      simp only [if_neg hvT]
      refine ⟨a, ?_, fun u hu => ?_, ?_⟩
      · have pf := D.pfun v hv
        have sub := (b.tree pf).1
        refine b.congr (fun R hR u hu => ?_)
        have huC := sub R hR hu
        exact rec7 u (D.cmp_lt v hv u huC) (apart u huC)
      · rw [if_neg (apart u hu)]
        exact c u hu
      · rw [c7 v hv hvT]
        exact d

/-- The processed part of the vertices after the loop. -/
theorem chk_outer_spec (D : Data n k es fs Cmp root pr dep path) (Z : Sizes V n H0 W es fs)
    {σ : Regs} (G : Glob n k H0 W es fs σ) (hn : n ≤ V)
    (hz : ∀ v < n, σ (H0 + 3 * n + v) = 0 ∧ σ (H0 + 6 * n + v) = 0)
    (hz' : ∀ a, W ≤ a → a < W + 3 * n → σ a = 0) :
    Runs V outer σ (fun t σ' => t ≤ (∑ v ∈ Finset.range n, wt n es fs v) + 10 * n + 10 ∧
      Keep n H0 W σ σ' ∧ ∃ j st QC, Inv V n k H0 W es fs Cmp pr path σ' j st QC ∧
        ∀ v < n, st v ≠ 0) := by
  have hH := Z.base
  have hlo := Z.lo
  have hhiV := Z.hiV
  unfold outer
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update (update σ 130 0) 131 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have e1 : ∀ a, a ≠ 130 → a ≠ 131 → σ1 a = σ a := by
    intro a a1 a2
    rw [hσ1, update_of_ne a2, update_of_ne a1]
  have keep1 : Keep n H0 W σ σ1 := fun a a1 _ _ => e1 a (by omega) (by omega)
  have q130 : σ1 130 = ((0 : ℕ) : ℤ) := by
    rw [hσ1, update_of_ne (by omega), update_self]; simp
  have q131 : σ1 131 = ((0 : ℕ) : ℤ) := by rw [hσ1, update_self]; simp
  have I1 : Inv V n k H0 W es fs Cmp pr path σ1 0 (fun _ => 0) (fun _ => ∅) := by
    refine ⟨G.keep keep1 hH hlo, fun v hv => ?_, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
      fun v hv _ => ?_, fun _ _ h => absurd rfl h, fun a a1 a2 => ?_⟩
    · rw [e1 _ (by omega) (by omega), (hz v hv).1]; simp
    · rw [e1 _ (by omega) (by omega)]; exact (hz v hv).2
    · rw [e1 _ (by omega) (by omega), hz' a a1 a2]
  refine r_mono (r_whileP (fun p τ => Keep n H0 W σ τ ∧ ∃ (i j : ℕ) (st : ℕ → ℕ)
      (QC : ℕ → Finset (Finset ℕ)), Inv V n k H0 W es fs Cmp pr path τ j st QC ∧
      τ 130 = (i : ℤ) ∧ τ 131 = (j : ℤ) ∧ i ≤ n ∧ j ≤ i ∧ (∀ v < i, st v ≠ 0) ∧
      (∑ v ∈ (Finset.range n).filter (fun v => st v = 0), wt n es fs v) + 10 * (n - i) ≤ p)
    ((∑ v ∈ Finset.range n, wt n es fs v) + 10 * n)
    (Q := fun t σ' => t ≤ (∑ v ∈ Finset.range n, wt n es fs v) + 10 * n + 1 ∧
      Keep n H0 W σ σ' ∧ ∃ j st QC, Inv V n k H0 W es fs Cmp pr path σ' j st QC ∧
        ∀ v < n, st v ≠ 0) ?_ ?_ ?_)
    (fun t σ' h => ⟨by have := h.1; omega, h.2⟩)
  · refine ⟨keep1, 0, 0, _, _, I1, q130, q131, by omega, le_rfl, fun v hv => absurd hv (by omega),
      ?_⟩
    rw [Finset.filter_true_of_mem (fun _ _ => rfl), Nat.sub_zero]
  · rintro p τ ⟨kτ, i, j, st, QC, I, t130, t131, hin, hji, hdone, hp⟩ hlt
    have t2 : τ 2 = (n : ℤ) := I.glob.cn.r2
    have hi : i < n := by
      rw [t130, t2] at hlt
      exact_mod_cast hlt
    have h8 : τ 8 = ((H0 + 3 * n : ℕ) : ℤ) := I.glob.cn.r8
    have h19 : τ 19 = ((0 : ℕ) : ℤ) := I.glob.cn.r19
    unfold outerBody
    refine r_seq (r_addN (H0 + 3 * n) i h8 t130 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 3 * n + i) (st i : ℤ) (update_self ..)
      (by rw [update_of_ne (by omega)]; exact I.stm i hi) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1 : Regs, τ1 = update (update τ 134 ((H0 + 3 * n + i : ℕ) : ℤ)) 135
        (st i : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have f1 : ∀ a, a ≠ 134 → a ≠ 135 → τ1 a = τ a := by
      intro a a1 a2
      rw [hτ1, update_of_ne a2, update_of_ne a1]
    have keepτ1 : Keep n H0 W τ τ1 := fun a a1 _ _ => f1 a (by omega) (by omega)
    have I' : Inv V n k H0 W es fs Cmp pr path τ1 j st QC := by
      have er : ∀ a, 140 ≤ a → τ1 a = τ a := fun a ha => f1 a (by omega) (by omega)
      refine ⟨I.glob.keep keepτ1 hH hlo, fun v hv => ?_, I.stle, I.closed, fun v hv h => ?_,
        fun v hv h => ?_, fun a a1 a2 => ?_⟩
      · rw [er _ (by omega)]; exact I.stm v hv
      · rw [er _ (by omega)]; exact I.fresh v hv h
      · obtain ⟨a, b, c, d⟩ := I.res v hv h
        refine ⟨a, ?_, c, by rw [er _ (by omega)]; exact d⟩
        refine b.congr (fun R hR u hu => ?_)
        have pf := D.pfun v hv
        have hun := D.cmp_lt v hv u ((b.tree pf).1 R hR hu)
        unfold rd
        rw [er _ (by omega), er _ (by omega), er _ (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      · rw [er _ (by omega)]; exact I.nn a a1 a2
    have s135 : τ1 135 = (st i : ℤ) := by rw [hτ1, update_self]
    have s19 : τ1 19 = ((0 : ℕ) : ℤ) := by rw [f1 19 (by omega) (by omega)]; exact h19
    have s130 : τ1 130 = (i : ℤ) := by rw [f1 130 (by omega) (by omega)]; exact t130
    have s131 : τ1 131 = (j : ℤ) := by rw [f1 131 (by omega) (by omega)]; exact t131
    have hif : Runs V (.ifle 135 19 compBody .skip) τ1 (fun t σ' =>
        Keep n H0 W τ1 σ' ∧ σ' 130 = (i : ℤ) ∧ ∃ (j' : ℕ) (st' : ℕ → ℕ)
          (QC' : ℕ → Finset (Finset ℕ)), Inv V n k H0 W es fs Cmp pr path σ' j' st' QC' ∧
          σ' 131 = (j' : ℤ) ∧ j' ≤ i + 1 ∧ (∀ v < i + 1, st' v ≠ 0) ∧
          t + (∑ v ∈ (Finset.range n).filter (fun v => st' v = 0), wt n es fs v)
            ≤ (∑ v ∈ (Finset.range n).filter (fun v => st v = 0), wt n es fs v) + 2) := by
      refine r_ifle (fun c => ?_) (fun c => ?_)
      · have hsti : st i = 0 := by
          rw [s135, s19] at c
          omega
        refine r_mono (comp_spec D Z I' hi hsti (by omega) s130 s131) ?_
        rintro t σ' ⟨ht, kk, a130, a131, h0, QC', I''⟩
        refine ⟨kk, a130, j + 1, _, QC', I'', a131, by omega, fun v hv => ?_, ?_⟩
        · show (if v ∈ Cmp i then j + 1 else st v) ≠ 0
          split
          · omega
          · rename_i hc
            by_cases e : v = i
            · exact absurd (e ▸ D.self i hi) hc
            · exact hdone v (by omega)
        · have split : (Finset.range n).filter (fun v => st v = 0)
              = (Finset.range n).filter (fun v => (if v ∈ Cmp i then j + 1 else st v) = 0)
                ∪ Cmp i := by
            ext v
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hv : v ∈ Cmp i
            · rw [if_pos hv]
              exact ⟨fun _ => Or.inr hv, fun _ =>
                ⟨Finset.mem_range.2 (D.cmp_lt i hi v hv), h0 v hv⟩⟩
            · rw [if_neg hv]
              exact ⟨fun h => Or.inl h, fun h => h.resolve_right hv⟩
          have disj : Disjoint ((Finset.range n).filter
              (fun v => (if v ∈ Cmp i then j + 1 else st v) = 0)) (Cmp i) := by
            rw [Finset.disjoint_left]
            intro v hv hv'
            rw [Finset.mem_filter, if_pos hv'] at hv
            omega
          rw [split, Finset.sum_union disj]
          omega
      · have hsti : st i ≠ 0 := by
          rw [s135, s19] at c
          omega
        refine r_skip ⟨Keep.refl _ _ _ _, s130, j, st, QC, I', s131, by omega, fun v hv => ?_,
          by omega⟩
        by_cases e : v = i
        · exact e ▸ hsti
        · exact hdone v (by omega)
    refine r_seq (r_mono hif ?_)
    rintro t τ2 ⟨kk, a130, j', st', QC', I'', a131, hj', hdone', htime⟩
    have t3 : τ2 3 = ((1 : ℕ) : ℤ) := I''.glob.cn.r3
    refine r_addN i 1 a130 t3 (by omega) ?_
    obtain ⟨τ3, hτ3⟩ : ∃ τ3 : Regs, τ3 = update τ2 130 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ3]
    have f3 : ∀ a, a ≠ 130 → τ3 a = τ2 a := fun a ha => by rw [hτ3, update_of_ne ha]
    have keep3 : Keep n H0 W τ2 τ3 := fun a a1 _ _ => f3 a (by omega)
    have I3 : Inv V n k H0 W es fs Cmp pr path τ3 j' st' QC' := by
      have er : ∀ a, 140 ≤ a → τ3 a = τ2 a := fun a ha => f3 a (by omega)
      refine ⟨I''.glob.keep keep3 hH hlo, fun v hv => ?_, I''.stle, I''.closed, fun v hv h => ?_,
        fun v hv h => ?_, fun a a1 a2 => ?_⟩
      · rw [er _ (by omega)]; exact I''.stm v hv
      · rw [er _ (by omega)]; exact I''.fresh v hv h
      · obtain ⟨a, b, c, d⟩ := I''.res v hv h
        refine ⟨a, ?_, c, by rw [er _ (by omega)]; exact d⟩
        refine b.congr (fun R hR u hu => ?_)
        have pf := D.pfun v hv
        have hun := D.cmp_lt v hv u ((b.tree pf).1 R hR hu)
        unfold rd
        rw [er _ (by omega), er _ (by omega), er _ (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      · rw [er _ (by omega)]; exact I''.nn a a1 a2
    refine ⟨(∑ v ∈ (Finset.range n).filter (fun v => st' v = 0), wt n es fs v)
      + 10 * (n - (i + 1)), ⟨?_, i + 1, j', st', QC', I3, ?_, ?_, by omega, hj', hdone',
      le_rfl⟩, by omega⟩
    · exact ((kτ.trans keepτ1).trans kk).trans keep3
    · rw [hτ3, update_self]
    · rw [f3 131 (by omega)]; exact a131
  · rintro t p τ ⟨kτ, i, j, st, QC, I, t130, _, hin, _, hdone, hp⟩ hnlt ht
    have t2 : τ 2 = (n : ℤ) := I.glob.cn.r2
    have hi : i = n := by
      rw [t130, t2] at hnlt
      have : ¬ i < n := by exact_mod_cast hnlt
      omega
    exact ⟨by omega, kτ, j, st, QC, I, fun v hv => hdone v (by omega)⟩

end

end MinDegST.F13
end

theorem solution : type_of% @MinDegST.F13.chk_outer_spec := @MinDegST.F13.chk_outer_spec
