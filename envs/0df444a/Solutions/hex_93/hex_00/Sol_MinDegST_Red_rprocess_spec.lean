-- Prove2me | solution 1 for MinDegST.Red.rprocess_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:32:10.856165+00:00
-- url     : https://prove2.me/submissions/1dd21831-f137-4fda-b4fa-1e00df9beda9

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

theorem mem_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {u v : ℕ} :
    u ∈ cls cov rep v ↔ u ∈ cov ∧ rep u = rep v := by simp [cls]

theorem mem_fam {cov : Finset ℕ} {rep : ℕ → ℕ} {R : Finset ℕ} :
    R ∈ fam cov rep ↔ ∃ v ∈ cov, cls cov rep v = R := by simp [fam]

theorem cls_congr {cov : Finset ℕ} {rep : ℕ → ℕ} {u v : ℕ} (h : rep u = rep v) :
    cls cov rep u = cls cov rep v := by simp [cls, h]

theorem self_mem_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {v : ℕ} (h : v ∈ cov) : v ∈ cls cov rep v :=
  mem_cls.2 ⟨h, rfl⟩

/-- Two classes of the family sharing a node are equal. -/
theorem fam_eq {cov : Finset ℕ} {rep : ℕ → ℕ} {R S : Finset ℕ} (hR : R ∈ fam cov rep)
    (hS : S ∈ fam cov rep) {v : ℕ} (h1 : v ∈ R) (h2 : v ∈ S) : R = S := by
  obtain ⟨a, _, rfl⟩ := mem_fam.1 hR
  obtain ⟨b, _, rfl⟩ := mem_fam.1 hS
  exact cls_congr ((mem_cls.1 h1).2.symm.trans (mem_cls.1 h2).2)

theorem fam_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {R : Finset ℕ} (hR : R ∈ fam cov rep) {v : ℕ}
    (h : v ∈ R) : v ∈ cov ∧ cls cov rep v = R := by
  obtain ⟨a, _, rfl⟩ := mem_fam.1 hR
  exact ⟨(mem_cls.1 h).1, cls_congr (mem_cls.1 h).2⟩

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

theorem UF.rep_rep (h : UF T pr cov up rep sz top) {v : ℕ} (hv : v ∈ cov) :
    rep (rep v) = rep v := h.root _ (h.rep_cov v hv) (h.up_rep v hv)

theorem UF.cls_rep (h : UF T pr cov up rep sz top) {v : ℕ} (hv : v ∈ cov) :
    cls cov rep (rep v) = cls cov rep v := cls_congr (h.rep_rep hv)

/-- The class of a root is connected, with top node `top`. -/
theorem UF.conn (h : UF T pr cov up rep sz top) {v : ℕ} (hv : v ∈ cov) :
    top (rep v) ∈ cls cov rep v ∧ ∀ u ∈ cls cov rep v, u ≠ top (rep v) →
      ∃ p ∈ cls cov rep v, pr u = p + 1 := by
  rw [← h.cls_rep hv]
  exact ⟨h.top_mem _ (h.rep_cov v hv) (h.up_rep v hv),
    h.top_par _ (h.rep_cov v hv) (h.up_rep v hv)⟩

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

/-- Hang the root `a` below the root `b`; the new class gets the top node `t`. -/
theorem UF.link (h : UF T pr cov up rep sz top) {a b t : ℕ} (ha : a ∈ cov) (hb : b ∈ cov)
    (hua : up a = a) (hub : up b = b) (hab : a ≠ b) (hsz : sz a ≤ sz b)
    (ht : t ∈ cls cov rep a ∪ cls cov rep b)
    (htp : ∀ u ∈ cls cov rep a ∪ cls cov rep b, u ≠ t →
      ∃ p ∈ cls cov rep a ∪ cls cov rep b, pr u = p + 1) :
    ∀ rep' : ℕ → ℕ, (∀ v, rep' v = if rep v = a then b else rep v) →
    UF T pr cov (update up a b) rep' (update sz b (sz a + sz b)) (update top b t) ∧
      (∀ v ∈ cov, (rep v = a ∨ rep v = b) →
        cls cov rep' v = cls cov rep a ∪ cls cov rep b) ∧
      (∀ v ∈ cov, ¬ (rep v = a ∨ rep v = b) → cls cov rep' v = cls cov rep v) ∧
      (∀ u v, rep u = rep v → rep' u = rep' v) ∧
      pot T cov (update up a b) + 1 = pot T cov up := by
  intro rep' hrep'
  have ra : rep a = a := h.root a ha hua
  have rb : rep b = b := h.root b hb hub
  have cm : ∀ u v, rep u = rep v → rep' u = rep' v := by
    intro u v e; rw [hrep', hrep', e]
  have r'b : ∀ v, (rep v = a ∨ rep v = b) → rep' v = b := by
    intro v hv
    rw [hrep']
    split_ifs with e
    · rfl
    · exact hv.resolve_left e
  have r'o : ∀ v, ¬ (rep v = a ∨ rep v = b) → rep' v = rep v := by
    intro v hv
    rw [hrep', if_neg (fun e => hv (Or.inl e))]
  have r'iff : ∀ v, rep' v = b ↔ (rep v = a ∨ rep v = b) := by
    intro v
    refine ⟨fun e => ?_, r'b v⟩
    by_contra hv
    rw [r'o v hv] at e
    exact hv (Or.inr e)
  have c1 : ∀ v ∈ cov, (rep v = a ∨ rep v = b) →
      cls cov rep' v = cls cov rep a ∪ cls cov rep b := by
    intro v _ hv
    ext u
    rw [Finset.mem_union, mem_cls, mem_cls, mem_cls, r'b v hv, r'iff, ra, rb]
    tauto
  have c2 : ∀ v ∈ cov, ¬ (rep v = a ∨ rep v = b) → cls cov rep' v = cls cov rep v := by
    intro v _ hv
    ext u
    rw [mem_cls, mem_cls, r'o v hv]
    refine and_congr_right (fun _ => ?_)
    by_cases hu : rep u = a ∨ rep u = b
    · rw [r'b u hu]
      constructor
      · intro e; exact absurd (Or.inr e.symm) hv
      · intro e; rw [e] at hu; exact absurd hu hv
    · rw [r'o u hu]
  have hdisj : Disjoint (cls cov rep a) (cls cov rep b) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_cls, ra] at h1
    rw [mem_cls, rb] at h2
    exact hab (h1.2.symm.trans h2.2)
  have hsa : sz a = (cls cov rep a).card := h.sz_root a ha hua
  have hsb : sz b = (cls cov rep b).card := h.sz_root b hb hub
  have hsum : sz a + sz b ≤ T.card := by
    rw [hsa, hsb, ← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card (fun u hu => h.sub ?_)
    rcases Finset.mem_union.1 hu with hu | hu <;> exact (mem_cls.1 hu).1
  have hupa : update up a b a = b := update_self ..
  have hupo : ∀ v, v ≠ a → update up a b v = up v := fun v hv => update_of_ne hv ..
  have root' : ∀ v ∈ cov, update up a b v = v → v ≠ a ∧ up v = v := by
    intro v _ e
    by_cases hv : v = a
    · subst hv; rw [hupa] at e; exact absurd e.symm hab
    · exact ⟨hv, by rwa [hupo v hv] at e⟩
  refine ⟨?_, c1, c2, cm, ?_⟩
  · constructor
    · exact h.sub
    · intro v hv
      by_cases e : rep v = a ∨ rep v = b
      · rw [r'b v e]; exact hb
      · rw [r'o v e]; exact h.rep_cov v hv
    · intro v hv
      by_cases e : v = a
      · subst e; rw [hupa]; exact hb
      · rw [hupo v e]; exact h.up_cov v hv
    · intro v hv
      by_cases e : v = a
      · subst e; rw [hupa, r'b b (Or.inr rb), r'b v (Or.inl ra)]
      · rw [hupo v e]; exact cm _ _ (h.rep_up v hv)
    · intro v hv e
      obtain ⟨hva, e'⟩ := root' v hv e
      have rv := h.root v hv e'
      rw [hrep', rv, if_neg hva]
    · intro v hv
      by_cases e : rep v = a ∨ rep v = b
      · rw [r'b v e, hupo b hab.symm, hub]
      · rw [r'o v e, hupo _ (fun h' => e (Or.inl h'))]
        exact h.up_rep v hv
    · intro v hv e
      by_cases hva : v = a
      · subst hva
        rw [hupa, update_of_ne hab, update_self]
        omega
      · rw [hupo v hva] at e ⊢
        have hvb : v ≠ b := fun h' => e (by rw [h', hub])
        rw [update_of_ne hvb]
        refine le_trans (h.size_up v hv e) ?_
        by_cases hw : up v = b
        · rw [hw, update_self]; omega
        · rw [update_of_ne hw]
    · intro v hv
      by_cases e : v = b
      · rw [e, update_self]; have := h.sz_pos b hb; omega
      · rw [update_of_ne e]; exact h.sz_pos v hv
    · intro v hv
      by_cases e : v = b
      · rw [e, update_self]; exact hsum
      · rw [update_of_ne e]; exact h.sz_le v hv
    · intro v hv e
      obtain ⟨hva, e'⟩ := root' v hv e
      have rv := h.root v hv e'
      by_cases hvb : v = b
      · rw [hvb, update_self, c1 b hb (Or.inr rb), Finset.card_union_of_disjoint hdisj, hsa, hsb]
      · rw [update_of_ne hvb, c2 v hv (by rw [rv]; tauto)]
        exact h.sz_root v hv e'
    · intro v hv e
      obtain ⟨hva, e'⟩ := root' v hv e
      have rv := h.root v hv e'
      by_cases hvb : v = b
      · rw [hvb, update_self, c1 b hb (Or.inr rb)]; exact ht
      · rw [update_of_ne hvb, c2 v hv (by rw [rv]; tauto)]
        exact h.top_mem v hv e'
    · intro v hv e
      obtain ⟨hva, e'⟩ := root' v hv e
      have rv := h.root v hv e'
      by_cases hvb : v = b
      · rw [hvb, update_self, c1 b hb (Or.inr rb)]; exact htp
      · rw [update_of_ne hvb, c2 v hv (by rw [rv]; tauto)]
        exact h.top_par v hv e'
  · unfold pot
    have e : cov.filter (fun v => update up a b v = v)
        = (cov.filter fun v => up v = v).erase a := by
      ext v
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hv, e⟩
        obtain ⟨h1, h2⟩ := root' v hv e
        exact ⟨h1, hv, h2⟩
      · rintro ⟨h1, hv, h2⟩
        exact ⟨hv, by rw [hupo v h1]; exact h2⟩
    have hmem : a ∈ cov.filter fun v => up v = v := Finset.mem_filter.2 ⟨ha, hua⟩
    have hpos := Finset.card_pos.2 ⟨a, hmem⟩
    rw [e, Finset.card_erase_of_mem hmem]
    omega

end uf

/-! ## Ancestors, and the parent of the deeper top -/

/-- `b` is the parent of `a` inside `S`. -/
def PStep (pr : ℕ → ℕ) (S : Finset ℕ) (a b : ℕ) : Prop := pr a = b + 1 ∧ a ∈ S ∧ b ∈ S

theorem PStep.chain_mono {pr : ℕ → ℕ} {S T : Finset ℕ} (hS : S ⊆ T) {a b : ℕ}
    (c : Relation.ReflTransGen (PStep pr S) a b) : Relation.ReflTransGen (PStep pr T) a b := by
  induction c with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail ⟨s.1, hS s.2.1, hS s.2.2⟩

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

theorem PStep.mono {a b : ℕ} (hS : S ⊆ T) (h : PStep pr S a b) : PStep pr T a b :=
  ⟨h.1, hS h.2.1, hS h.2.2⟩

theorem pstep_unique : Relator.RightUnique (PStep pr T) := by
  intro a b c h1 h2
  have := h1.1.symm.trans h2.1
  omega

theorem IsRooted.dep_step (h : IsRooted T r pr dep) {a b : ℕ} (s : PStep pr T a b) :
    dep a = dep b + 1 := by
  obtain ⟨e, ha, hb⟩ := s
  by_cases har : a = r
  · subst har
    rcases h.pr_root with h0 | ⟨c, hc, h1⟩
    · omega
    · have : c = b := by omega
      exact absurd (this ▸ hb) hc
  · obtain ⟨p, _, e1, e2⟩ := h.par a ha har
    have : p = b := by omega
    rw [← this]; exact e2

theorem IsRooted.dep_chain (h : IsRooted T r pr dep) {a b : ℕ}
    (c : Relation.ReflTransGen (PStep pr T) a b) : dep b ≤ dep a ∧ (dep b = dep a → b = a) := by
  induction c with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ s ih =>
    have := h.dep_step s
    exact ⟨by omega, fun e => by omega⟩

/-- In a connected set every node reaches the top along parents inside the set. -/
theorem IsRooted.conn_chain (h : IsRooted T r pr dep) (hS : S ⊆ T) {s : ℕ}
    (hs : ∀ v ∈ S, v ≠ s → ∃ p ∈ S, pr v = p + 1) {v : ℕ} (hv : v ∈ S) :
    Relation.ReflTransGen (PStep pr S) v s := by
  induction hd : dep v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    by_cases e : v = s
    · rw [e]
    · obtain ⟨p, hp, ep⟩ := hs v hv e
      have st : PStep pr S v p := ⟨ep, hv, hp⟩
      have := h.dep_step (st.mono hS)
      exact Relation.ReflTransGen.head st (ih (dep p) (by omega) hp rfl)

theorem IsRooted.conn_root (h : IsRooted T r pr dep) : Conn pr T :=
  ⟨r, h.root_mem, fun v hv e => by
    obtain ⟨p, hp, e1, _⟩ := h.par v hv e
    exact ⟨p, hp, e1⟩⟩

/-- Between two nodes of a chain, the one of smaller depth is further along. -/
theorem IsRooted.chain_order (h : IsRooted T r pr dep) {x a b : ℕ}
    (ha : Relation.ReflTransGen (PStep pr T) x a) (hb : Relation.ReflTransGen (PStep pr T) x b)
    (hd : dep b ≤ dep a) : Relation.ReflTransGen (PStep pr T) a b := by
  rcases Relation.ReflTransGen.total_of_right_unique pstep_unique ha hb with c | c
  · exact c
  · have := h.dep_chain c
    have e : a = b := this.2 (le_antisymm this.1 hd)
    rw [e]

/-- A node between `v ∈ S` and the top of `S` lies in `S`. -/
theorem IsRooted.between (h : IsRooted T r pr dep) (hS : S ⊆ T) {s v u : ℕ}
    (hs : ∀ v ∈ S, v ≠ s → ∃ p ∈ S, pr v = p + 1) (hsS : s ∈ S) (hv : v ∈ S)
    (c1 : Relation.ReflTransGen (PStep pr T) v u)
    (c2 : Relation.ReflTransGen (PStep pr T) u s) : u ∈ S := by
  have key : ∀ w, Relation.ReflTransGen (PStep pr T) v w → dep s ≤ dep w → w ∈ S := by
    intro w c
    induction c with
    | refl => intro _; exact hv
    | @tail b c _ st ih =>
      intro hd
      have hdb := h.dep_step st
      have hb : b ∈ S := ih (by omega)
      have hbs : b ≠ s := by
        intro e; rw [e] at hdb; omega
      obtain ⟨p, hp, ep⟩ := hs b hb hbs
      have := st.1.symm.trans ep
      have e : c = p := by omega
      rw [e]; exact hp
  exact key u c1 (h.dep_chain c2).1

/-- The parent of the deeper of the tops of two disjoint connected sets `A ∋ x`, `B ∋ y` lies in
every connected set containing `x` and `y`. -/
theorem IsRooted.top_parent (h : IsRooted T r pr dep) {A B : Finset ℕ} (hA : A ⊆ T) (hB : B ⊆ T)
    {ta tb x y : ℕ} (hta : ta ∈ A) (htap : ∀ v ∈ A, v ≠ ta → ∃ p ∈ A, pr v = p + 1)
    (htb : tb ∈ B) (htbp : ∀ v ∈ B, v ≠ tb → ∃ p ∈ B, pr v = p + 1)
    (hx : x ∈ A) (hy : y ∈ B) (hdisj : Disjoint A B) (hd : dep tb ≤ dep ta) :
    ∃ p ∈ T, pr ta = p + 1 ∧ ∀ S ⊆ T, Conn pr S → x ∈ S → y ∈ S → p ∈ S := by
  have xa : Relation.ReflTransGen (PStep pr T) x ta :=
    PStep.chain_mono hA (h.conn_chain hA htap hx)
  have yb : Relation.ReflTransGen (PStep pr T) y tb :=
    PStep.chain_mono hB (h.conn_chain hB htbp hy)
  have main : ∀ S ⊆ T, Conn pr S → x ∈ S → y ∈ S →
      ∃ p ∈ T, pr ta = p + 1 ∧ p ∈ S := by
    intro S hS ⟨s, hsS, hsp⟩ hxS hyS
    have xs : Relation.ReflTransGen (PStep pr T) x s :=
      PStep.chain_mono hS (h.conn_chain hS hsp hxS)
    have ys : Relation.ReflTransGen (PStep pr T) y s :=
      PStep.chain_mono hS (h.conn_chain hS hsp hyS)
    by_cases hlt : dep s < dep ta
    · have c : Relation.ReflTransGen (PStep pr T) ta s := h.chain_order xa xs hlt.le
      rcases Relation.ReflTransGen.cases_head c with e | ⟨p, st, rest⟩
      · rw [e] at hlt; omega
      · refine ⟨p, st.2.2, st.1, h.between hS hsp hsS hxS (xa.tail st) rest⟩
    · exfalso
      have hle : dep ta ≤ dep s := by omega
      have hsA : s ∈ A :=
        h.between hA htap hta hx xs (h.chain_order xs xa hle)
      have hsB : s ∈ B :=
        h.between hB htbp htb hy ys (h.chain_order ys yb (le_trans hd hle))
      exact Finset.disjoint_left.1 hdisj hsA hsB
  obtain ⟨p, hp, e, _⟩ := main T (Finset.Subset.refl _) h.conn_root (hA hx) (hB hy)
  refine ⟨p, hp, e, fun S hS hc hxS hyS => ?_⟩
  obtain ⟨q, _, eq, hq⟩ := main S hS hc hxS hyS
  have : q = p := by omega
  exact this ▸ hq

end anc

/-! ## One merge step from the invariant of the merge loop -/

/-- The invariant of the loop that merges along the path `P`, starting from `(cov₀, rep₀)`. -/
structure MInv (cov₀ : Finset ℕ) (rep₀ : ℕ → ℕ) (P cov : Finset ℕ) (rep : ℕ → ℕ) : Prop where
  mono : cov₀ ⊆ cov
  coarse : ∀ u ∈ cov₀, ∀ v ∈ cov₀, rep₀ u = rep₀ v → rep u = rep v
  small : ∀ v ∈ cov, (v ∈ cov₀ ∧ cls cov rep v = cls cov₀ rep₀ v ∧ Disjoint (cls cov₀ rep₀ v) P) ∨
    cls cov rep v ⊆ merged (fam cov₀ rep₀) P

theorem sub_merged_of_meet {cov₀ P : Finset ℕ} {rep₀ : ℕ → ℕ} {v : ℕ} (hv : v ∈ cov₀)
    (hm : (cls cov₀ rep₀ v ∩ P).Nonempty) : cls cov₀ rep₀ v ⊆ merged (fam cov₀ rep₀) P := by
  intro u hu
  refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, ?_, hu⟩)
  exact Finset.mem_filter.2 ⟨mem_fam.2 ⟨v, hv, rfl⟩, hm⟩

theorem MInv.start (cov₀ : Finset ℕ) (rep₀ : ℕ → ℕ) (P : Finset ℕ) :
    MInv cov₀ rep₀ P cov₀ rep₀ := by
  refine ⟨Finset.Subset.refl _, fun _ _ _ _ h => h, fun v hv => ?_⟩
  by_cases hm : (cls cov₀ rep₀ v ∩ P).Nonempty
  · exact Or.inr (sub_merged_of_meet hv hm)
  · refine Or.inl ⟨hv, rfl, ?_⟩
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.1 hm

/-- A class meeting `P` lies inside the merged set. -/
theorem MInv.meet {cov₀ P cov : Finset ℕ} {rep₀ rep : ℕ → ℕ} (h : MInv cov₀ rep₀ P cov rep)
    {v w : ℕ} (hv : v ∈ cov) (hw : w ∈ cls cov rep v) (hwP : w ∈ P) :
    cls cov rep v ⊆ merged (fam cov₀ rep₀) P := by
  rcases h.small v hv with ⟨_, e, d⟩ | s
  · rw [e] at hw
    exact absurd hwP (Finset.disjoint_left.1 d hw)
  · exact s

theorem MInv.finish {cov₀ P cov : Finset ℕ} {rep₀ rep : ℕ → ℕ} (h : MInv cov₀ rep₀ P cov rep)
    {x y : ℕ} (hx : x ∈ cov) (hxP : x ∈ P) (hPsub : P ⊆ cls cov rep x)
    (_hy : y ∈ cov) :
    fam cov rep = insert (merged (fam cov₀ rep₀) P)
      ((fam cov₀ rep₀).filter fun R => ¬ (R ∩ P).Nonempty) := by
  have hxx : x ∈ cls cov rep x := self_mem_cls hx
  have hC : cls cov rep x = merged (fam cov₀ rep₀) P := by
    refine Finset.Subset.antisymm (h.meet hx hxx hxP) ?_
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨R, hR, huR⟩ := Finset.mem_biUnion.1 hu
      rw [Finset.mem_filter] at hR
      obtain ⟨hR, w, hw⟩ := hR
      rw [Finset.mem_inter] at hw
      obtain ⟨a, ha, rfl⟩ := mem_fam.1 hR
      have h1 := mem_cls.1 hw.1
      have h2 := mem_cls.1 huR
      have e : rep u = rep w :=
        h.coarse u h2.1 w h1.1 (h2.2.trans h1.2.symm)
      have hwC := mem_cls.1 (hPsub hw.2)
      exact mem_cls.2 ⟨h.mono h2.1, e.trans hwC.2⟩
    · exact hPsub hu
  ext R
  rw [Finset.mem_insert, Finset.mem_filter]
  constructor
  · intro hR
    obtain ⟨v, hv, rfl⟩ := mem_fam.1 hR
    rcases h.small v hv with ⟨hv0, e, d⟩ | s
    · refine Or.inr ⟨mem_fam.2 ⟨v, hv0, e.symm⟩, ?_⟩
      rw [e, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
      exact d
    · left
      rw [← hC] at s ⊢
      exact fam_eq hR (mem_fam.2 ⟨x, hx, rfl⟩) (self_mem_cls hv) (s (self_mem_cls hv))
  · rintro (rfl | ⟨hR, hm⟩)
    · exact mem_fam.2 ⟨x, hx, hC⟩
    · obtain ⟨v, hv0, rfl⟩ := mem_fam.1 hR
      have hv : v ∈ cov := h.mono hv0
      rcases h.small v hv with ⟨_, e, _⟩ | s
      · exact mem_fam.2 ⟨v, hv, e⟩
      · exfalso
        -- the class of `v` is then the merged class, so `v` lies in an old class meeting `P`
        have hCv : cls cov rep v = cls cov rep x :=
          fam_eq (mem_fam.2 ⟨v, hv, rfl⟩) (mem_fam.2 ⟨x, hx, rfl⟩) (self_mem_cls hv)
            (hC ▸ s (self_mem_cls hv))
        have hvM : v ∈ merged (fam cov₀ rep₀) P := s (self_mem_cls hv)
        rcases Finset.mem_union.1 hvM with hu | hu
        · obtain ⟨R, hR', hvR⟩ := Finset.mem_biUnion.1 hu
          rw [Finset.mem_filter] at hR'
          have : R = cls cov₀ rep₀ v :=
            fam_eq hR'.1 hR hvR (self_mem_cls hv0)
          exact hm (this ▸ hR'.2)
        · exact hm ⟨v, Finset.mem_inter.2 ⟨self_mem_cls hv0, hu⟩⟩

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

theorem UFrame.reg {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : UFrame n H0 T σ σ')
    (hH : 128 ≤ H0) {a : ℕ} (ha : a < 41 ∨ (71 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega)

theorem UFrame.const {n H0 k : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : UFrame n H0 T σ σ')
    (hH : 128 ≤ H0) (c : Const n H0 k σ) : Const n H0 k σ' :=
  c.frame (fun a ha => h.reg hH (by omega))

/-! ## `find` -/

theorem size_double {a b : ℕ} (ha : 1 ≤ a) (h : 2 * a ≤ b) : Nat.size a + 1 ≤ Nat.size b := by
  have e : Nat.size (a <<< 1) = Nat.size a + 1 := Nat.size_shiftLeft (by omega) 1
  rw [← e, Nat.shiftLeft_eq]
  exact Nat.size_le_size (by omega)

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

theorem find_spec (g : Inst n H0 V T r pr dep) (c : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    {x : ℕ} (hx : x ∈ cov) (h42 : σ 42 = (x : ℤ)) :
    Runs V find σ (fun t σ' => t ≤ fc n ∧ σ' 42 = (rep x : ℤ) ∧
      (∀ a, a < 42 ∨ 48 ≤ a → σ' a = σ a)) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  unfold find
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_whileP (fun p τ => (∀ a, a < 42 ∨ 48 ≤ a → τ a = σ a) ∧ ∃ y ∈ cov, rep y = rep x ∧
      τ 42 = (y : ℤ) ∧
      ((τ 43 = 1 ∧ 10 * (Nat.size n + 1 - Nat.size (sz y)) + 10 ≤ p) ∨
        (τ 43 = 0 ∧ y = rep x)))
    (10 * (Nat.size n + 1) + 10) ?_ ?_ ?_
  · refine ⟨fun a ha => ?_, x, hx, rfl, ?_, Or.inl ⟨?_, ?_⟩⟩
    · simp (disch := omega) only [update_of_ne]
    · simp (disch := omega) only [update_of_ne, h42]
    · exact update_self ..
    · omega
  · rintro p τ ⟨hk, y, hy, hr, h42', hcase⟩ hlt
    have h19 : τ 19 = 0 := by rw [hk 19 (by omega)]; exact c.r19
    have h3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [hk 3 (by omega)]; exact c.r3
    have h11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [hk 11 (by omega)]; exact c.r11
    obtain ⟨h43, hp⟩ : τ 43 = 1 ∧ 10 * (Nat.size n + 1 - Nat.size (sz y)) + 10 ≤ p := by
      rcases hcase with h | ⟨h, _⟩
      · exact h
      · rw [h19, h] at hlt; exact absurd hlt (lt_irrefl _)
    have hyn : y < n := g.sub y (u.sub hy)
    have hzc := u.up_cov y hy
    have hzn : up y < n := g.sub _ (u.sub hzc)
    have hmem : τ (H0 + 6 * n + y) = ((up y + 1 : ℕ) : ℤ) := by
      rw [hk _ (by omega), m.up_mem y (u.sub hy), if_pos hy]
    unfold findBody
    refine r_seq (r_addN (H0 + 6 * n) y (by exact h11) h42' (by omega) ?_)
    refine r_seq (r_loadN (H0 + 6 * n + y) ((up y + 1 : ℕ) : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, hmem]) ?_)
    refine r_seq (r_addN y 1 (by simp (disch := omega) only [update_of_ne, h42'])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    have hstep : up y ≠ y → ∀ (τ' : Regs), τ' 45 = ((up y + 1 : ℕ) : ℤ) → τ' 3 = ((1 : ℕ) : ℤ) →
        τ' 43 = 1 → (∀ a, a < 42 ∨ 48 ≤ a → τ' a = σ a) →
        Runs V (.sub 42 45 3) τ' (fun t σ' => t = 1 ∧
          (∀ a, a < 42 ∨ 48 ≤ a → σ' a = σ a) ∧ ∃ y ∈ cov, rep y = rep x ∧
          σ' 42 = (y : ℤ) ∧ σ' 43 = 1 ∧ 10 * (Nat.size n + 1 - Nat.size (sz y)) + 20 ≤ p) := by
      intro hne τ' e45 e3 e43 ek
      refine r_subN (up y + 1) 1 e45 e3 (by omega) (by omega) ?_
      refine ⟨rfl, fun a ha => ?_, up y, hzc, (u.rep_up y hy).trans hr, ?_, ?_, ?_⟩
      · simp (disch := omega) only [update_of_ne]; exact ek a ha
      · rw [update_self]; simp
      · simp (disch := omega) only [update_of_ne, e43]
      · have h1 := size_double (u.sz_pos y hy) (u.size_up y hy hne)
        have h2 : Nat.size (sz (up y)) ≤ Nat.size n :=
          Nat.size_le_size (le_trans (u.sz_le _ hzc) hTn)
        omega
    refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
    · refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
      · have e : up y = y := by
          simp (disch := omega) only [update_self, update_of_ne] at h1 h2
          omega
        have : y = rep x := by
          have := u.root y hy e
          omega
        refine r_const (by simp) ?_
        refine ⟨0, ⟨fun a ha => ?_, y, hy, hr, ?_, Or.inr ⟨update_self .., this⟩⟩, by omega⟩
        · simp (disch := omega) only [update_of_ne]; exact hk a ha
        · simp (disch := omega) only [update_of_ne, h42']
      · have hne : up y ≠ y := by
          intro e
          simp (disch := omega) only [update_self, update_of_ne] at h2
          rw [e] at h2; exact h2 le_rfl
        refine r_mono (hstep hne _ (by simp (disch := omega) only [update_of_ne, update_self])
          (by simp (disch := omega) only [update_of_ne, h3])
          (by simp (disch := omega) only [update_of_ne, h43])
          (fun a ha => by simp (disch := omega) only [update_of_ne]; exact hk a ha)) ?_
        rintro t σ' ⟨ht, e1, y', hy', hr', e2, e3, e4⟩
        exact ⟨10 * (Nat.size n + 1 - Nat.size (sz y')) + 10,
          ⟨e1, y', hy', hr', e2, Or.inl ⟨e3, le_rfl⟩⟩, by omega⟩
    · have hne : up y ≠ y := by
        intro e
        simp (disch := omega) only [update_self, update_of_ne] at h1
        rw [e] at h1; exact h1 le_rfl
      refine r_mono (hstep hne _ (by simp (disch := omega) only [update_of_ne, update_self])
        (by simp (disch := omega) only [update_of_ne, h3])
        (by simp (disch := omega) only [update_of_ne, h43])
        (fun a ha => by simp (disch := omega) only [update_of_ne]; exact hk a ha)) ?_
      rintro t σ' ⟨ht, e1, y', hy', hr', e2, e3, e4⟩
      exact ⟨10 * (Nat.size n + 1 - Nat.size (sz y')) + 10,
        ⟨e1, y', hy', hr', e2, Or.inl ⟨e3, le_rfl⟩⟩, by omega⟩
  · rintro t p τ ⟨hk, y, hy, hr, h42', hcase⟩ hnlt ht
    have h19 : τ 19 = 0 := by rw [hk 19 (by omega)]; exact c.r19
    rcases hcase with ⟨h, _⟩ | ⟨_, h⟩
    · rw [h19, h] at hnlt; exact absurd Int.zero_lt_one hnlt
    · refine ⟨?_, by rw [h42', h], hk⟩
      unfold fc; omega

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

theorem union_spec (g : Inst n H0 V T r pr dep) (cn : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    {c d : ℕ} (hc : c ∈ cov) (hd : d ∈ cov) (huc : up c = c) (hud : up d = d) (hcd : c ≠ d)
    (hpar : ∃ p ∈ cls cov rep d, pr (top c) = p + 1)
    (h59 : σ 59 = (c : ℤ)) (h42 : σ 42 = (d : ℤ)) :
    Runs V union σ (fun t σ' => t ≤ 20 ∧ UFrame n H0 T σ σ' ∧
      (∀ a, a < 59 ∨ 71 ≤ a → a < 128 → σ' a = σ a) ∧
      ∃ up' rep' sz' top', UF T pr cov up' rep' sz' top' ∧
        UMem n H0 T pr dep σ' cov up' sz' top' qc ∧
        (∀ v ∈ cov, (rep v = c ∨ rep v = d) → cls cov rep' v = cls cov rep c ∪ cls cov rep d) ∧
        (∀ v ∈ cov, ¬ (rep v = c ∨ rep v = d) → cls cov rep' v = cls cov rep v) ∧
        (∀ x y, rep x = rep y → rep' x = rep' y) ∧
        pot T cov up' + 1 = pot T cov up) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hcn := g.sub c (u.sub hc)
  have hdn := g.sub d (u.sub hd)
  have h12 := cn.r12
  have h13 := cn.r13
  have h11 := cn.r11
  have h3 := cn.r3
  have hsc := m.sz_mem c hc
  have hsd := m.sz_mem d hd
  have hszc : sz c ≤ n := le_trans (u.sz_le c hc) hTn
  have hszd : sz d ≤ n := le_trans (u.sz_le d hd) hTn
  have htd : top d ∈ cls cov rep d := u.top_mem d hd hud
  have htdcov : top d ∈ cov := (mem_cls.1 htd).1
  have htdn := g.sub _ (u.sub htdcov)
  -- the connectivity of the union, with top node `top d`
  have htp : ∀ v ∈ cls cov rep c ∪ cls cov rep d, v ≠ top d →
      ∃ p ∈ cls cov rep c ∪ cls cov rep d, pr v = p + 1 := by
    intro v hv hne
    rcases Finset.mem_union.1 hv with hv | hv
    · by_cases e : v = top c
      · obtain ⟨p, hp, ep⟩ := hpar
        exact ⟨p, Finset.mem_union_right _ hp, e ▸ ep⟩
      · obtain ⟨p, hp, ep⟩ := u.top_par c hc huc v hv e
        exact ⟨p, Finset.mem_union_left _ hp, ep⟩
    · obtain ⟨p, hp, ep⟩ := u.top_par d hd hud v hv hne
      exact ⟨p, Finset.mem_union_right _ hp, ep⟩
  unfold union
  refine r_seq (r_addN (H0 + 7 * n) c h12 h59 (by omega) ?_)
  refine r_seq (r_loadN (H0 + 7 * n + c) (sz c : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, hsc]) ?_)
  refine r_seq (r_addN (H0 + 7 * n) d (by simp (disch := omega) only [update_of_ne, h12])
    (by simp (disch := omega) only [update_of_ne, h42]) (by omega) ?_)
  refine r_seq (r_loadN (H0 + 7 * n + d) (sz d : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, hsd]) ?_)
  have hsum : sz c + sz d ≤ V := by omega
  refine r_seq (r_addN (sz c) (sz d) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) hsum ?_)
  refine r_ifle (fun hle => ?_) (fun hle => ?_)
  · have hle' : sz c ≤ sz d := by
      simp (disch := omega) only [update_self, update_of_ne] at hle
      exact_mod_cast hle
    refine r_seq (r_addN (H0 + 6 * n) c (by simp (disch := omega) only [update_of_ne, h11])
      (by simp (disch := omega) only [update_of_ne, h59]) (by omega) ?_)
    refine r_seq (r_addN d 1 (by simp (disch := omega) only [update_of_ne, h42])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    refine r_seq (r_storeN (H0 + 6 * n + c) ((d + 1 : ℕ) : ℤ)
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self]) ?_)
    refine r_storeN (H0 + 7 * n + d) ((sz c + sz d : ℕ) : ℤ)
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_
    obtain ⟨u', c1, c2, cm, hpot⟩ := u.link (a := c) (b := d) (t := top d) hc hd huc hud hcd hle'
      (Finset.mem_union_right _ htd) htp (fun v => if rep v = c then d else rep v) (fun _ => rfl)
    refine ⟨by omega, ?_, ?_, _, _, _, _, u', ?_, c1, c2, cm, hpot⟩
    · intro a h1 h2 _
      have := h2 c (u.sub hc)
      have := h2 d (u.sub hd)
      simp (disch := omega) only [update_of_ne]
    · intro a ha ha'
      simp (disch := omega) only [update_of_ne]
    · constructor
      · intro v hv
        have := g.sub v hv
        by_cases e : v = c
        · subst e
          rw [if_pos hc, update_self]
          simp (disch := omega) only [update_of_ne, update_self]
        · simp (disch := omega) only [update_of_ne]
          rw [m.up_mem v hv]
      · intro v hv
        have := g.sub v (u.sub hv)
        by_cases e : v = d
        · subst e
          simp (disch := omega) only [update_self]
        · simp (disch := omega) only [update_of_ne]
          exact m.sz_mem v hv
      · intro v hv hr
        have := g.sub v (u.sub hv)
        have hvc : v ≠ c := by
          intro e; subst e; rw [update_self] at hr; exact hcd hr.symm
        rw [update_of_ne hvc] at hr
        by_cases e : v = d
        · subst e
          simp (disch := omega) only [update_of_ne, update_self]
          exact m.top_mem _ hd hud
        · simp (disch := omega) only [update_of_ne]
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
        have := m.len_le u.sub
        simp (disch := omega) only [update_of_ne]
        exact m.q_mem i hi
      · simp (disch := omega) only [update_of_ne]
        exact m.tail
      · exact m.q_nodup
      · exact m.q_set
  · have hle' : sz d ≤ sz c := by
      simp (disch := omega) only [update_self, update_of_ne] at hle
      have : ¬ sz c ≤ sz d := by exact_mod_cast hle
      omega
    refine r_seq (r_addN (H0 + 6 * n) d (by simp (disch := omega) only [update_of_ne, h11])
      (by simp (disch := omega) only [update_of_ne, h42]) (by omega) ?_)
    refine r_seq (r_addN c 1 (by simp (disch := omega) only [update_of_ne, h59])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    refine r_seq (r_storeN (H0 + 6 * n + d) ((c + 1 : ℕ) : ℤ)
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self]) ?_)
    refine r_seq (r_storeN (H0 + 7 * n + c) ((sz c + sz d : ℕ) : ℤ)
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
    refine r_seq (r_addN (H0 + 8 * n) d (by simp (disch := omega) only [update_of_ne, h13])
      (by simp (disch := omega) only [update_of_ne, h42]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 8 * n + d) (top d : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]; exact m.top_mem d hd hud) ?_)
    refine r_seq (r_addN (H0 + 8 * n) c (by simp (disch := omega) only [update_of_ne, h13])
      (by simp (disch := omega) only [update_of_ne, h59]) (by omega) ?_)
    refine r_storeN (H0 + 8 * n + c) (top d : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_
    have htp' : ∀ v ∈ cls cov rep d ∪ cls cov rep c, v ≠ top d →
        ∃ p ∈ cls cov rep d ∪ cls cov rep c, pr v = p + 1 := by
      rw [Finset.union_comm]; exact htp
    obtain ⟨u', c1, c2, cm, hpot⟩ := u.link (a := d) (b := c) (t := top d) hd hc hud huc hcd.symm
      hle' (Finset.mem_union_left _ htd) htp' (fun v => if rep v = d then c else rep v)
      (fun _ => rfl)
    rw [Nat.add_comm (sz d)] at u'
    refine ⟨by omega, ?_, ?_, _, _, _, _, u', ?_, ?_, ?_, cm, hpot⟩
    · intro a h1 h2 _
      have := h2 c (u.sub hc)
      have := h2 d (u.sub hd)
      simp (disch := omega) only [update_of_ne]
    · intro a ha ha'
      simp (disch := omega) only [update_of_ne]
    · constructor
      · intro v hv
        have := g.sub v hv
        by_cases e : v = d
        · subst e
          rw [if_pos hd, update_self]
          simp (disch := omega) only [update_of_ne, update_self]
        · simp (disch := omega) only [update_of_ne]
          rw [m.up_mem v hv]
      · intro v hv
        have := g.sub v (u.sub hv)
        by_cases e : v = c
        · subst e
          simp (disch := omega) only [update_of_ne, update_self]
        · simp (disch := omega) only [update_of_ne]
          exact m.sz_mem v hv
      · intro v hv hr
        have := g.sub v (u.sub hv)
        have hvd : v ≠ d := by
          intro e; subst e; rw [update_self] at hr; exact hcd hr
        rw [update_of_ne hvd] at hr
        by_cases e : v = c
        · subst e
          simp (disch := omega) only [update_self]
        · simp (disch := omega) only [update_of_ne]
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
        have := m.len_le u.sub
        simp (disch := omega) only [update_of_ne]
        exact m.q_mem i hi
      · simp (disch := omega) only [update_of_ne]
        exact m.tail
      · exact m.q_nodup
      · exact m.q_set
    · intro v hv h
      rw [c1 v hv h.symm, Finset.union_comm]
    · intro v hv h
      exact c2 v hv (fun h' => h h'.symm)

end uops

/-! ## `merge` -/

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

/-- The state during the merge loop that started from `(cov₀, rep₀)` along the edge `x y`. -/
structure LState (n H0 : ℕ) (T : Finset ℕ) (pr dep : ℕ → ℕ) (σ : Regs) (cov₀ : Finset ℕ)
    (rep₀ : ℕ → ℕ) (P : Finset ℕ) (qc₀ : List ℕ) (x y : ℕ) (cov : Finset ℕ)
    (up rep sz top : ℕ → ℕ) (qc : List ℕ) : Prop where
  uf : UF T pr cov up rep sz top
  mem : UMem n H0 T pr dep σ cov up sz top qc
  inv : MInv cov₀ rep₀ P cov rep
  pre : qc₀ <+: qc
  hx : x ∈ cov
  hy : y ∈ cov
  r50 : σ 50 = (x : ℤ)
  r51 : σ 51 = (y : ℤ)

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

theorem pot_le (T cov : Finset ℕ) (up : ℕ → ℕ) (h : cov ⊆ T) : pot T cov up ≤ 2 * T.card := by
  unfold pot
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_filter_le cov (fun v => up v = v)
  omega

/-! ## The frame of the whole procedure -/

/-! ## Initial regions -/

theorem r_assoc {V : ℕ} {a b c : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h : Runs V (.seq (.seq a b) c) σ Q) : Runs V (.seq a (.seq b c)) σ Q := by
  obtain ⟨k, σ', e, hQ⟩ := h
  cases e with
  | seq _ _ _ σ1 _ k1 k2 hab hc =>
    cases hab with
    | seq _ _ _ σ0 _ k0 k3 ha hb =>
      refine ⟨k0 + (k3 + k2), σ', .seq _ _ _ _ _ _ _ ha (.seq _ _ _ _ _ _ _ hb hc), ?_⟩
      rwa [← Nat.add_assoc]

/-! ## The queue of covered nodes -/

/-! ## Member lists -/

end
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

end MinDegST.Red
end

section
/-! The merge along an edge, recording for each newly covered node the edge and a neighbour of the
node on the path. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem RFrame.trans {n H0 W : ℕ} {T : Finset ℕ} {σ σ₁ σ₂ : Regs} (h1 : RFrame n H0 W T σ σ₁)
    (h2 : RFrame n H0 W T σ₁ σ₂) : RFrame n H0 W T σ σ₂ :=
  fun a x y z w u => (h2 a x y z w u).trans (h1 a x y z w u)

theorem _root_.MinDegST.Reg.UFrame.rframe {n H0 W : ℕ} {T : Finset ℕ} {σ σ' : Regs}
    (h : UFrame n H0 T σ σ') : RFrame n H0 W T σ σ' := fun a x _ y z _ => h a x y z

theorem RFrame.const {n H0 k W : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : RFrame n H0 W T σ σ')
    (hH : 128 ≤ H0) (hW : H0 + 15 * n + 8 ≤ W) (c : Const n H0 k σ) : Const n H0 k σ' :=
  c.frame (fun a ha => h a (by omega) (by omega) (fun v _ => by omega) (by omega) (by omega))

/-- The records during the merge loop that started in `σ₀` with covered set `cov₀`. -/
structure RInv (n H0 V W : ℕ) (pr : ℕ → ℕ) (path : ℕ → ℕ → Finset ℕ) (σ₀ σ : Regs)
    (cov₀ cov : Finset ℕ) (x y : ℕ) : Prop where
  reg : WReg n H0 V W σ
  old : ∀ v ∈ cov₀, v < n → σ (W + v) = σ₀ (W + v) ∧ σ (W + n + v) = σ₀ (W + n + v) ∧
    σ (W + 2 * n + v) = σ₀ (W + 2 * n + v)
  sub : ∀ v ∈ cov₀, v < n
  new : ∀ v ∈ cov, v ∉ cov₀ →
    NbrRec pr path (rd σ W) (rd σ (W + n)) (rd σ (W + 2 * n)) x y v
  lt : ∀ v ∈ cov, v < n
  nn : (∀ a, W ≤ a → a < W + 3 * n → 0 ≤ σ₀ a) → ∀ a, W ≤ a → a < W + 3 * n → 0 ≤ σ a

theorem RInv.old_rd {n H0 V W : ℕ} {pr : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ} {σ₀ σ : Regs}
    {cov₀ cov : Finset ℕ} {x y : ℕ} (h : RInv n H0 V W pr path σ₀ σ cov₀ cov x y) (v : ℕ)
    (hv : v ∈ cov₀) : rd σ W v = rd σ₀ W v ∧ rd σ (W + n) v = rd σ₀ (W + n) v ∧
      rd σ (W + 2 * n) v = rd σ₀ (W + 2 * n) v := by
  obtain ⟨a, b, c⟩ := h.old v hv (h.sub v hv)
  unfold rd
  rw [a, b, c]
  exact ⟨rfl, rfl, rfl⟩

theorem RInv.frame {n H0 V W : ℕ} {pr : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ} {σ₀ σ σ' : Regs}
    {cov₀ cov T : Finset ℕ} {x y : ℕ} (h : RInv n H0 V W pr path σ₀ σ cov₀ cov x y)
    (_hT : ∀ v ∈ T, v < n)
    (e : ∀ a, 100 ≤ a ∧ a ≤ 102 → σ' a = σ a)
    (e' : ∀ a, W ≤ a → a < W + 3 * n → σ' a = σ a) :
    RInv n H0 V W pr path σ₀ σ' cov₀ cov x y := by
  have ew : ∀ v < n, σ' (W + v) = σ (W + v) ∧ σ' (W + n + v) = σ (W + n + v) ∧
      σ' (W + 2 * n + v) = σ (W + 2 * n + v) := fun v hv =>
    ⟨e' _ (by omega) (by omega), e' _ (by omega) (by omega), e' _ (by omega) (by omega)⟩
  refine ⟨⟨h.reg.lo, h.reg.hi, ?_, ?_, ?_⟩, fun v hv hn => ?_, h.sub, fun v hv hv' => ?_, h.lt,
    fun h0 a h1 h2 => by rw [e' a h1 h2]; exact h.nn h0 a h1 h2⟩
  · rw [e 100 (by omega)]; exact h.reg.r100
  · rw [e 101 (by omega)]; exact h.reg.r101
  · rw [e 102 (by omega)]; exact h.reg.r102
  · obtain ⟨a, b, c⟩ := ew v hn
    obtain ⟨a', b', c'⟩ := h.old v hv hn
    exact ⟨a.trans a', b.trans b', c.trans c'⟩
  · obtain ⟨a, b, c⟩ := ew v (h.lt v hv)
    have := h.new v hv hv'
    unfold NbrRec rd at this ⊢
    rw [a, b, c]
    exact this

theorem RInv.start {n H0 V W : ℕ} {pr : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ} {σ : Regs}
    (wr : WReg n H0 V W σ) (cov : Finset ℕ) {x y : ℕ} (h : ∀ v ∈ cov, v < n := by assumption) :
    RInv n H0 V W pr path σ σ cov cov x y :=
  ⟨wr, fun _ _ _ => ⟨rfl, rfl, rfl⟩, h, fun _ h1 h2 => absurd h1 h2, h, fun h0 => h0⟩

theorem RInv.cover {n H0 V W : ℕ} {pr : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ} {σ₀ σ σ' : Regs}
    {cov₀ cov T : Finset ℕ} {x y p z : ℕ} (h : RInv n H0 V W pr path σ₀ σ cov₀ cov x y)
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) (hp : p ∈ T) (hpc : p ∉ cov)
    (hmono : cov₀ ⊆ cov) (f : RFrame n H0 W T σ σ')
    (wx : σ' (W + p) = (x : ℤ)) (wy : σ' (W + n + p) = (y : ℤ))
    (wz : σ' (W + 2 * n + p) = (z : ℤ))
    (wo : ∀ a, W ≤ a → a < W + 3 * n → a ≠ W + p → a ≠ W + n + p → a ≠ W + 2 * n + p →
      σ' a = σ a)
    (hz : z ∈ path x y) (hzp : pr p = z + 1 ∨ pr z = p + 1) :
    RInv n H0 V W pr path σ₀ σ' cov₀ (insert p cov) x y := by
  have hpn := hT p hp
  have ew : ∀ v < n, v ≠ p → σ' (W + v) = σ (W + v) ∧ σ' (W + n + v) = σ (W + n + v) ∧
      σ' (W + 2 * n + v) = σ (W + 2 * n + v) := fun v hv hvp =>
    ⟨wo _ (by omega) (by omega) (by omega) (by omega) (by omega),
      wo _ (by omega) (by omega) (by omega) (by omega) (by omega),
      wo _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hlo := h.reg.lo
  have er : ∀ a, 100 ≤ a ∧ a ≤ 102 → σ' a = σ a := fun a ha =>
    f a (by omega) (by omega) (fun v _ => by omega) (by omega) (by omega)
  refine ⟨⟨h.reg.lo, h.reg.hi, ?_, ?_, ?_⟩, fun v hv hn => ?_, h.sub, fun v hv hv' => ?_, ?_,
    fun h0 a h1 h2 => ?_⟩
  · rw [er 100 (by omega)]; exact h.reg.r100
  · rw [er 101 (by omega)]; exact h.reg.r101
  · rw [er 102 (by omega)]; exact h.reg.r102
  · have hvp : v ≠ p := fun e => hpc (e ▸ hmono hv)
    obtain ⟨a, b, c⟩ := ew v hn hvp
    obtain ⟨a', b', c'⟩ := h.old v hv hn
    exact ⟨a.trans a', b.trans b', c.trans c'⟩
  · by_cases hvp : v = p
    · subst hvp
      unfold NbrRec rd
      rw [wx, wy, wz]
      simp only [Int.toNat_natCast]
      exact ⟨trivial, trivial, hz, hzp⟩
    · have hvc := (Finset.mem_insert.1 hv).resolve_left hvp
      obtain ⟨a, b, c⟩ := ew v (h.lt v hvc) hvp
      have := h.new v hvc hv'
      unfold NbrRec rd at this ⊢
      rw [a, b, c]
      exact this
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hpn
    · exact h.lt v hv
  · by_cases a1 : a = W + p
    · rw [a1, wx]; exact Int.natCast_nonneg _
    by_cases a2 : a = W + n + p
    · rw [a2, wy]; exact Int.natCast_nonneg _
    by_cases a3 : a = W + 2 * n + p
    · rw [a3, wz]; exact Int.natCast_nonneg _
    rw [wo a h1 h2 a1 a2 a3]
    exact h.nn h0 a h1 h2

theorem rcover_spec {n H0 V k W : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ} {cov : Finset ℕ}
    {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}
    (g : Inst n H0 V T r pr dep) (c : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    (wr : WReg n H0 V W σ)
    {p x y z : ℕ} (hp : p ∈ T) (hn : p ∉ cov) (h61 : σ 61 = (p : ℤ))
    (h50 : σ 50 = (x : ℤ)) (h51 : σ 51 = (y : ℤ)) (h60 : σ 60 = (z : ℤ))
    (_hx : x < n) (_hy : y < n) (_hz : z < n) :
    Runs V rcover σ (fun t σ' => t = 16 ∧
      UMem n H0 T pr dep σ' (insert p cov) (update up p p) (update sz p 1) (update top p p)
        (qc ++ [p]) ∧
      RFrame n H0 W T σ σ' ∧ (∀ a, a < 41 ∨ (42 ≤ a ∧ a < 62) ∨ (65 ≤ a ∧ a < 103) ∨
        (104 ≤ a ∧ a < 128) → σ' a = σ a) ∧
      σ' (W + p) = (x : ℤ) ∧ σ' (W + n + p) = (y : ℤ) ∧ σ' (W + 2 * n + p) = (z : ℤ) ∧
      (∀ a, W ≤ a → a < W + 3 * n → a ≠ W + p → a ≠ W + n + p → a ≠ W + 2 * n + p →
        σ' a = σ a)) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hpn := g.sub p hp
  have hlo := wr.lo
  have hhi := wr.hi
  have h3 := c.r3
  unfold rcover
  refine r_seq (r_mono (cover_spec g c u m hp hn h61) ?_)
  rintro t σ1 ⟨ht, m1, f1, k1⟩
  have hqlen : qc.length + 1 ≤ n := by
    have h := m1.len_le (Finset.insert_subset hp u.sub)
    rw [List.length_append, List.length_singleton] at h
    omega
  have hqc : ∀ a, H0 + 11 * n ≤ a → σ1 a = σ a := by
    intro a ha
    refine f1 a ?_ (fun v hv => ?_) (by omega)
    · omega
    · have := g.sub v hv
      omega
  have e100 : σ1 100 = (W : ℤ) := by
    rw [f1 100 (by omega) (fun v _ => by omega) (by omega)]; exact wr.r100
  have e101 : σ1 101 = ((W + n : ℕ) : ℤ) := by
    rw [f1 101 (by omega) (fun v _ => by omega) (by omega)]; exact wr.r101
  have e102 : σ1 102 = ((W + 2 * n : ℕ) : ℤ) := by
    rw [f1 102 (by omega) (fun v _ => by omega) (by omega)]; exact wr.r102
  have e61 : σ1 61 = (p : ℤ) := by rw [k1 61 (by omega)]; exact h61
  have e50 : σ1 50 = (x : ℤ) := by rw [k1 50 (by omega)]; exact h50
  have e51 : σ1 51 = (y : ℤ) := by rw [k1 51 (by omega)]; exact h51
  have e60 : σ1 60 = (z : ℤ) := by rw [k1 60 (by omega)]; exact h60
  unfold recw
  refine r_seq (r_addN W p e100 e61 (by omega) ?_)
  refine r_seq (r_storeN (W + p) (x : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e50]) ?_)
  refine r_seq (r_addN (W + n) p (by simp (disch := omega) only [update_of_ne, e101])
    (by simp (disch := omega) only [update_of_ne, e61]) (by omega) ?_)
  refine r_seq (r_storeN (W + n + p) (y : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e51]) ?_)
  refine r_seq (r_addN (W + 2 * n) p (by simp (disch := omega) only [update_of_ne, e102])
    (by simp (disch := omega) only [update_of_ne, e61]) (by omega) ?_)
  refine r_storeN (W + 2 * n + p) (z : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e60]) ?_
  have keep : ∀ a, a ≠ 103 → a ≠ W + p → a ≠ W + n + p → a ≠ W + 2 * n + p →
      (update (update (update (update (update (update σ1 103 ((W + p : ℕ) : ℤ)) (W + p) (x : ℤ))
        103 ((W + n + p : ℕ) : ℤ)) (W + n + p) (y : ℤ)) 103 ((W + 2 * n + p : ℕ) : ℤ))
        (W + 2 * n + p) (z : ℤ)) a = σ1 a := by
    intro a a1 a2 a3 a4
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine m1.frame g.sub (Finset.insert_subset hp u.sub) (by simpa using hqlen) hH
      (keep 41 (by omega) (by omega) (by omega) (by omega))
      (fun a h1 h2 _ => keep a (by omega) (by omega) (by omega) (by omega))
  · intro a h1 h2 h3' h4 h5
    rw [keep a h2 (h5 p hp).1 (h5 p hp).2.1 (h5 p hp).2.2]
    exact f1 a h1 h3' h4
  · intro a ha
    rw [keep a (by omega) (by omega) (by omega) (by omega)]
    exact k1 a (by omega)
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp only [update_self]
  · intro a a1 a2 a3 a4 a5
    rw [keep a (by omega) a3 a4 a5]
    exact hqc a (by omega)

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

/-- One iteration when the two classes differ. -/
theorem rmstep_spec {W : ℕ} {σ₀ : Regs} (g : Inst n H0 V T r pr dep) (hP : IsPathFun T pr path) {σ : Regs}
    (cn : Const n H0 k σ) {cov₀ : Finset ℕ} {rep₀ : ℕ → ℕ} {qc₀ : List ℕ} {x y : ℕ}
    (hxT : x ∈ T) (hyT : y ∈ T) {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ}
    (s : LState n H0 T pr dep σ cov₀ rep₀ (path x y) qc₀ x y cov up rep sz top qc)
    (R : RInv n H0 V W pr path σ₀ σ cov₀ cov x y)
    (hne : rep x ≠ rep y) (h53 : σ 53 = (rep x : ℤ)) (h54 : σ 54 = (rep y : ℤ)) :
    Runs V rmstep σ (fun t σ' => t ≤ 2 * fc n + 86 ∧ RFrame n H0 W T σ σ' ∧ σ' 52 = σ 52 ∧
      ∃ cov' up' rep' sz' top' qc',
        LState n H0 T pr dep σ' cov₀ rep₀ (path x y) qc₀ x y cov' up' rep' sz' top' qc' ∧
        cov ⊆ cov' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧
        pot T cov' up' + 1 ≤ pot T cov up ∧ RInv n H0 V W pr path σ₀ σ' cov₀ cov' x y) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have u := s.uf
  have m := s.mem
  have h13 := cn.r13
  have h10 := cn.r10
  have h9 := cn.r9
  have h3 := cn.r3
  have h11 := cn.r11
  have h19 := cn.r19
  have ha := u.rep_cov x s.hx
  have hb := u.rep_cov y s.hy
  have haa := u.up_rep x s.hx
  have hbb := u.up_rep y s.hy
  have han := g.sub _ (u.sub ha)
  have hbn := g.sub _ (u.sub hb)
  have hta := u.top_mem _ ha haa
  have htb := u.top_mem _ hb hbb
  have htac := (mem_cls.1 hta).1
  have htbc := (mem_cls.1 htb).1
  have htan := g.sub _ (u.sub htac)
  have htbn := g.sub _ (u.sub htbc)
  have hda := g.dep_le _ (u.sub htac)
  have hdb := g.dep_le _ (u.sub htbc)
  -- the choice of the deeper class
  have hpick : Runs V pickDeep σ (fun t σ' => t ≤ 15 ∧ (∀ a, a < 55 ∨ 61 ≤ a → σ' a = σ a) ∧
      ∃ c o : ℕ, ((c = rep x ∧ o = rep y) ∨ (c = rep y ∧ o = rep x)) ∧
        dep (top o) ≤ dep (top c) ∧ σ' 59 = (c : ℤ) ∧ σ' 60 = (top c : ℤ)) := by
    unfold pickDeep
    refine r_seq (r_addN (H0 + 8 * n) (rep x) h13 h53 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 8 * n + rep x) (top (rep x) : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]; exact m.top_mem _ ha haa) ?_)
    refine r_seq (r_addN (H0 + 8 * n) (rep y) (by simp (disch := omega) only [update_of_ne, h13])
      (by simp (disch := omega) only [update_of_ne, h54]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 8 * n + rep y) (top (rep y) : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]; exact m.top_mem _ hb hbb) ?_)
    refine r_seq (r_addN (H0 + 5 * n) (top (rep x))
      (by simp (disch := omega) only [update_of_ne, h10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 5 * n + top (rep x)) (dep (top (rep x)) : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]; exact m.dep_mem _ (u.sub htac)) ?_)
    refine r_seq (r_addN (H0 + 5 * n) (top (rep y))
      (by simp (disch := omega) only [update_of_ne, h10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 5 * n + top (rep y)) (dep (top (rep y)) : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]; exact m.dep_mem _ (u.sub htbc)) ?_)
    refine r_ifle (fun hle => ?_) (fun hle => ?_)
    · have hle' : dep (top (rep y)) ≤ dep (top (rep x)) := by
        simp (disch := omega) only [update_self, update_of_ne] at hle
        exact_mod_cast hle
      refine r_seq (r_copy ?_)
      refine r_copy ?_
      refine ⟨by omega, fun a ha => by simp (disch := omega) only [update_of_ne],
        rep x, rep y, Or.inl ⟨rfl, rfl⟩, hle', ?_, ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self, h53]
      · simp (disch := omega) only [update_of_ne, update_self]
    · have hle' : dep (top (rep x)) ≤ dep (top (rep y)) := by
        simp (disch := omega) only [update_self, update_of_ne] at hle
        have : ¬ dep (top (rep y)) ≤ dep (top (rep x)) := by exact_mod_cast hle
        omega
      refine r_seq (r_copy ?_)
      refine r_copy ?_
      refine ⟨by omega, fun a ha => by simp (disch := omega) only [update_of_ne],
        rep y, rep x, Or.inr ⟨rfl, rfl⟩, hle', ?_, ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self, h54]
      · simp (disch := omega) only [update_of_ne, update_self]
  unfold rmstep
  refine r_seq (r_mono hpick ?_)
  rintro t1 σ1 ⟨ht1, hk1, c, o, hco, hdep, h59, h60⟩
  -- the facts about the chosen class
  have hcc : c ∈ cov ∧ up c = c ∧ rep c = c := by
    rcases hco with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨ha, haa, u.rep_rep s.hx⟩
    · exact ⟨hb, hbb, u.rep_rep s.hy⟩
  have hoc : o ∈ cov ∧ up o = o ∧ rep o = o := by
    rcases hco with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hb, hbb, u.rep_rep s.hy⟩
    · exact ⟨ha, haa, u.rep_rep s.hx⟩
  have hcone : c ≠ o := by
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hne, hne.symm]
  have hclsT : ∀ v, cls cov rep v ⊆ T := fun v w hw => u.sub (mem_cls.1 hw).1
  have hdisj : Disjoint (cls cov rep c) (cls cov rep o) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_cls, hcc.2.2] at h1
    rw [mem_cls, hoc.2.2] at h2
    exact hcone (h1.2.symm.trans h2.2)
  -- the two endpoints
  obtain ⟨xc, xo, hxc, hxo, hends⟩ : ∃ xc xo, xc ∈ cls cov rep c ∧ xo ∈ cls cov rep o ∧
      ((xc = x ∧ xo = y) ∨ (xc = y ∧ xo = x)) := by
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, y, mem_cls.2 ⟨s.hx, (u.rep_rep s.hx).symm⟩,
        mem_cls.2 ⟨s.hy, (u.rep_rep s.hy).symm⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨y, x, mem_cls.2 ⟨s.hy, (u.rep_rep s.hy).symm⟩,
        mem_cls.2 ⟨s.hx, (u.rep_rep s.hx).symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have htc := u.top_mem c hcc.1 hcc.2.1
  obtain ⟨p, hpT, hpar, hpS⟩ := g.tree.top_parent (hclsT c) (hclsT o) htc
    (u.top_par c hcc.1 hcc.2.1) (u.top_mem o hoc.1 hoc.2.1) (u.top_par o hoc.1 hoc.2.1)
    hxc hxo hdisj hdep
  have hpn := g.sub p hpT
  have htcT := hclsT c htc
  have htcn := g.sub _ htcT
  -- p lies on the path
  have hpP : p ∈ path x y := by
    refine hpS _ (hP.sub x hxT y hyT) (hP.conn x hxT y hyT) ?_ ?_
    · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hP.left _ hxT _ hyT, hP.right _ hxT _ hyT]
    · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hP.right _ hxT _ hyT, hP.left _ hxT _ hyT]
  have hxP : x ∈ path x y := hP.left x hxT y hyT
  have hyP : y ∈ path x y := hP.right x hxT y hyT
  have hpnc : p ∉ cls cov rep c := by
    intro h
    have s1 : PStep pr T (top c) p := ⟨hpar, htcT, hpT⟩
    have d1 := g.tree.dep_step s1
    have d2 := g.tree.dep_chain
      (PStep.chain_mono (hclsT c) (g.tree.conn_chain (hclsT c) (u.top_par c hcc.1 hcc.2.1) h))
    omega
  have htcP : top c ∈ path x y := by
    obtain ⟨s0, hs0, hsp⟩ := hP.conn x hxT y hyT
    have hsubP := hP.sub x hxT y hyT
    have ps := PStep.chain_mono hsubP (g.tree.conn_chain hsubP hsp hpP)
    have xta := PStep.chain_mono (hclsT c) (g.tree.conn_chain (hclsT c) (u.top_par c hcc.1 hcc.2.1) hxc)
    have hxcP : xc ∈ path x y := by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hxP, hyP]
    exact g.tree.between hsubP hsp hs0 hxcP xta (ps.head ⟨hpar, htcT, hpT⟩)
  have hWlo := R.reg.lo
  have hWhi := R.reg.hi
  have e9 : σ1 9 = ((H0 + 4 * n : ℕ) : ℤ) := by rw [hk1 9 (by omega)]; exact h9
  have e3 : σ1 3 = ((1 : ℕ) : ℤ) := by rw [hk1 3 (by omega)]; exact h3
  have e11 : σ1 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [hk1 11 (by omega)]; exact h11
  have epar : σ1 (H0 + 4 * n + top c) = ((p + 1 : ℕ) : ℤ) := by
    rw [hk1 _ (by omega), m.par_mem _ htcT, hpar]
  have eup : σ1 (H0 + 6 * n + p) = if p ∈ cov then ((up p + 1 : ℕ) : ℤ) else 0 := by
    rw [hk1 _ (by omega)]; exact m.up_mem p hpT
  refine r_seq (r_addN (H0 + 4 * n) (top c) e9 h60 (by omega) ?_)
  refine r_seq (r_loadN (H0 + 4 * n + top c) ((p + 1 : ℕ) : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, epar]) ?_)
  refine r_seq (r_subN (p + 1) 1 (update_self ..) (by simp (disch := omega) only [update_of_ne, e3])
    (by omega) (by omega) ?_)
  refine r_seq (r_addN (H0 + 6 * n) p (by simp (disch := omega) only [update_of_ne, e11])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_seq (r_loadN (H0 + 6 * n + p) (if p ∈ cov then ((up p + 1 : ℕ) : ℤ) else 0)
    (update_self ..) (by simp (disch := omega) only [update_of_ne, eup]) ?_)
  obtain ⟨σ2, hσ2⟩ : ∃ σ2 : Regs, σ2 =
      update (update (update (update (update σ1 61 ((H0 + 4 * n + top c : ℕ) : ℤ)) 61
        ((p + 1 : ℕ) : ℤ)) 61 ((p + 1 - 1 : ℕ) : ℤ)) 62 ((H0 + 6 * n + p : ℕ) : ℤ)) 63
        (if p ∈ cov then ((up p + 1 : ℕ) : ℤ) else 0) := ⟨_, rfl⟩
  rw [← hσ2]
  have k2 : ∀ a, a < 61 ∨ 64 ≤ a → σ2 a = σ1 a := by
    intro a ha
    rw [hσ2]
    simp (disch := omega) only [update_of_ne]
  have k20 : ∀ a, a < 55 ∨ 64 ≤ a → σ2 a = σ a := by
    intro a ha
    rw [k2 a (by omega), hk1 a (by omega)]
  have f2 : UFrame n H0 T σ σ2 := fun a h1 _ _ => k20 a (by omega)
  have q61 : σ2 61 = (p : ℤ) := by
    rw [hσ2]
    simp (disch := omega) only [update_of_ne, update_self]
    simp
  have q63 : σ2 63 = if p ∈ cov then ((up p + 1 : ℕ) : ℤ) else 0 := by
    rw [hσ2, update_self]
  have q19 : σ2 19 = 0 := by rw [k20 19 (by omega)]; exact h19
  have m2 : UMem n H0 T pr dep σ2 cov up sz top qc :=
    m.frame g.sub u.sub (le_trans (m.len_le u.sub) hTn) hH (k20 41 (by omega))
      (fun a h1 _ _ => k20 a (by omega))
  -- cover `p` if necessary
  have R2 : RInv n H0 V W pr path σ₀ σ2 cov₀ cov x y :=
    R.frame g.sub (fun a ha => k20 a (by omega)) (fun a ha _ => k20 a (by omega))
  have q60 : σ2 60 = (top c : ℤ) := by rw [k2 60 (by omega)]; exact h60
  have q50 : σ2 50 = (x : ℤ) := by rw [k20 50 (by omega)]; exact s.r50
  have q51 : σ2 51 = (y : ℤ) := by rw [k20 51 (by omega)]; exact s.r51
  have hcover : Runs V (.ifle 63 19 rcover .skip) σ2 (fun t σ' => t ≤ 17 ∧ RFrame n H0 W T σ2 σ' ∧
      (∀ a, a < 41 ∨ (42 ≤ a ∧ a < 62) ∨ (65 ≤ a ∧ a < 103) ∨ (104 ≤ a ∧ a < 128) → σ' a = σ2 a) ∧
      ∃ cov' up' rep' sz' top' qc', UF T pr cov' up' rep' sz' top' ∧
        UMem n H0 T pr dep σ' cov' up' sz' top' qc' ∧ cov ⊆ cov' ∧ p ∈ cov' ∧ qc <+: qc' ∧
        MInv cov₀ rep₀ (path x y) cov' rep' ∧ (∀ v ∈ cov, rep' v = rep v) ∧
        (∀ v ∈ cov, cls cov' rep' v = cls cov rep v) ∧
        pot T cov' up' ≤ pot T cov up ∧ RInv n H0 V W pr path σ₀ σ' cov₀ cov' x y) := by
    refine r_ifle (fun hle => ?_) (fun hle => ?_)
    · have hpc : p ∉ cov := by
        intro hpc
        rw [q63, q19, if_pos hpc] at hle
        omega
      have c2' : Const n H0 k σ2 := f2.const hH cn
      refine r_mono (rcover_spec (x := x) (y := y) (z := top c) g c2' u m2 R2.reg hpT hpc q61
        q50 q51 q60 (g.sub x hxT) (g.sub y hyT) htcn) ?_
      rintro t σ' ⟨ht, m', f', k', wx, wy, wz, wo⟩
      obtain ⟨u', c1, c2, hpot⟩ := u.cover hpT hpc
      have hrep : ∀ v ∈ cov, update rep p p v = rep v :=
        fun v hv => update_of_ne (fun (e : v = p) => hpc (e ▸ hv)) ..
      refine ⟨by omega, f', k', _, _, _, _, _, _, u', m', Finset.subset_insert _ _,
        Finset.mem_insert_self _ _, List.prefix_append _ _, ?_, hrep, c2, by omega, ?_⟩
      · refine ⟨s.inv.mono.trans (Finset.subset_insert _ _), ?_, ?_⟩
        · intro a ha b hb e
          rw [hrep a (s.inv.mono ha), hrep b (s.inv.mono hb)]
          exact s.inv.coarse a ha b hb e
        · intro v hv
          rcases Finset.mem_insert.1 hv with rfl | hv
          · right
            rw [c1, Finset.singleton_subset_iff]
            exact Finset.mem_union_right _ hpP
          · rw [c2 v hv]
            exact s.inv.small v hv
      · refine R2.cover g.sub hH hpT hpc ?_ f' wx wy wz wo htcP (Or.inr hpar)
        exact s.inv.mono
    · have hpc : p ∈ cov := by
        by_contra hpc
        rw [q63, q19, if_neg hpc] at hle
        exact hle le_rfl
      refine r_skip ?_
      exact ⟨by omega, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, cov, up, rep, sz, top, qc, u, m2,
        Finset.Subset.refl _, hpc, List.prefix_refl _, s.inv, fun _ _ => rfl, fun _ _ => rfl,
        le_rfl, R2⟩
  refine r_seq (r_mono hcover ?_)
  rintro t3 σ3 ⟨ht3, f3, k3, cov', up', rep', sz', top', qc', u', m3, hsub, hpc, hpre, inv', hrep,
    hcls, hpot, R3⟩
  have c3 : Const n H0 k σ3 :=
    (f2.const hH cn).frame (fun a ha => k3 a (by omega))
  have q61' : σ3 61 = (p : ℤ) := by rw [k3 61 (by omega)]; exact q61
  refine r_seq (r_copy ?_)
  rw [q61']
  have c4 : Const n H0 k (update σ3 42 (p : ℤ)) :=
    c3.frame (fun a ha => by simp (disch := omega) only [update_of_ne])
  have m4 : UMem n H0 T pr dep (update σ3 42 (p : ℤ)) cov' up' sz' top' qc' :=
    m3.frame g.sub u'.sub (le_trans (m3.len_le u'.sub) hTn) hH
      (by simp (disch := omega) only [update_of_ne])
      (fun a h1 _ _ => by simp (disch := omega) only [update_of_ne])
  refine r_seq (r_mono (find_spec g c4 u' m4 hpc (update_self ..)) ?_)
  rintro t5 σ5 ⟨ht5, h42, k5⟩
  have k53 : ∀ a, a < 42 ∨ 48 ≤ a → σ5 a = σ3 a := by
    intro a ha
    rw [k5 a ha]
    simp (disch := omega) only [update_of_ne]
  have c5 : Const n H0 k σ5 := c3.frame (fun a ha => k53 a (by omega))
  have m5 : UMem n H0 T pr dep σ5 cov' up' sz' top' qc' :=
    m3.frame g.sub u'.sub (le_trans (m3.len_le u'.sub) hTn) hH (k53 41 (by omega))
      (fun a h1 _ _ => k53 a (by omega))
  -- union of the class of `c` with the class of `p`
  have hcov' : c ∈ cov' := hsub hcc.1
  have hrc : rep' c = c := by rw [hrep c hcc.1, hcc.2.2]
  have huc' : up' c = c := by
    have := u'.up_rep c hcov'
    rwa [hrc] at this
  have hclsc : cls cov' rep' c = cls cov rep c := hcls c hcc.1
  have htopc : top' c ∈ cls cov rep c ∧ ∀ w ∈ cls cov rep c, w ≠ top' c →
      ∃ q ∈ cls cov rep c, pr w = q + 1 := by
    rw [← hclsc]
    exact ⟨u'.top_mem c hcov' huc', u'.top_par c hcov' huc'⟩
  have htop : top' c = top c := by
    by_contra hne'
    obtain ⟨q1, hq1, e1⟩ := htopc.2 _ htc (Ne.symm hne')
    obtain ⟨q2, hq2, e2⟩ := u.top_par c hcc.1 hcc.2.1 _ htopc.1 hne'
    have h1 := g.tree.conn_chain (hclsT c) (u.top_par c hcc.1 hcc.2.1) htopc.1
    have h2 := g.tree.conn_chain (hclsT c) htopc.2 htc
    have d1 := g.tree.dep_chain (PStep.chain_mono (hclsT c) h1)
    have d2 := g.tree.dep_chain (PStep.chain_mono (hclsT c) h2)
    exact hne' (d2.2 (le_antisymm d2.1 d1.1))
  set d := rep' p with hd
  have hdc : d ∈ cov' := u'.rep_cov p hpc
  have hud : up' d = d := u'.up_rep p hpc
  have hpcls : p ∈ cls cov' rep' d := by
    rw [hd, u'.cls_rep hpc]; exact self_mem_cls hpc
  have hcd : c ≠ d := by
    intro e
    rw [← e, hclsc] at hpcls
    exact hpnc hpcls
  have c59 : σ5 59 = (c : ℤ) := by
    rw [k53 59 (by omega), k3 59 (by omega), k2 59 (by omega)]; exact h59
  refine r_mono (union_spec g c5 u' m5 hcov' hdc huc' hud hcd ⟨p, hpcls, by rw [htop]; exact hpar⟩
    c59 h42) ?_
  rintro t6 σ6 ⟨ht6, f6, k6, up6, rep6, sz6, top6, u6, m6, cl1, cl2, cm, hpot6⟩
  have f35 : UFrame n H0 T σ3 σ5 := fun a h1 _ _ => k53 a (by omega)
  have fall : RFrame n H0 W T σ σ6 :=
    (((f2.rframe.trans f3).trans f35.rframe).trans f6.rframe)
  have keep : ∀ a, a = 50 ∨ a = 51 ∨ a = 52 → σ6 a = σ a := by
    intro a ha
    rw [k6 a (by omega) (by omega), k53 a (by omega), k3 a (by omega), k20 a (by omega)]
  have R6 : RInv n H0 V W pr path σ₀ σ6 cov₀ cov' x y :=
    R3.frame g.sub
      (fun a ha => by rw [k6 a (by omega) (by omega), k53 a (by omega)])
      (fun a ha _ => by
        rw [f6 a (by omega) (fun v hv => by have := g.sub v hv; omega) (by omega),
          k53 a (by omega)])
  refine ⟨by unfold fc at *; omega, fall, keep 52 (by omega), cov', up6, rep6, sz6, top6, qc',
    ?_, hsub, ?_, by omega, R6⟩
  · refine ⟨u6, m6, ?_, s.pre.trans hpre, hsub s.hx, hsub s.hy,
      by rw [keep 50 (by omega)]; exact s.r50, by rw [keep 51 (by omega)]; exact s.r51⟩
    -- the invariant of the merge loop
    have hdd : rep' d = d := u'.rep_rep hpc
    have m1 : cls cov' rep' c ⊆ merged (fam cov₀ rep₀) (path x y) := by
      have hxcc : xc ∈ cls cov' rep' c := by rw [hclsc]; exact hxc
      refine inv'.meet hcov' hxcc ?_
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hP.left _ hxT _ hyT, hP.right _ hxT _ hyT]
    have m2' : cls cov' rep' d ⊆ merged (fam cov₀ rep₀) (path x y) :=
      inv'.meet hdc hpcls hpP
    refine ⟨inv'.mono, fun a ha b hb e => cm _ _ (inv'.coarse a ha b hb e), fun v hv => ?_⟩
    by_cases hv' : rep' v = c ∨ rep' v = d
    · right
      rw [cl1 v hv hv']
      exact Finset.union_subset m1 m2'
    · rw [cl2 v hv hv']
      exact inv'.small v hv
  · intro a ha b hb e
    exact cm _ _ (by rw [hrep a ha, hrep b hb]; exact e)

theorem rmerge_spec {W : ℕ} (g : Inst n H0 V T r pr dep) (hP : IsPathFun T pr path) {σ : Regs}
    (cn : Const n H0 k σ) {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ}
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc) {x y : ℕ}
    (hx : x ∈ cov) (hy : y ∈ cov) (hadj : y ∈ adj x)
    (h50 : σ 50 = (x : ℤ)) (h51 : σ 51 = (y : ℤ)) (wr : WReg n H0 V W σ) :
    Runs V rmerge σ (fun t σ' => RFrame n H0 W T σ σ' ∧
      ∃ cov' up' rep' sz' top' qc', UF T pr cov' up' rep' sz' top' ∧
        UMem n H0 T pr dep σ' cov' up' sz' top' qc' ∧ cov ⊆ cov' ∧ qc <+: qc' ∧
        (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧ rep' x = rep' y ∧
        Relation.ReflTransGen (Step adj path) (fam cov rep) (fam cov' rep') ∧
        t + mc n * pot T cov' up' ≤ mc n * pot T cov up + mc n ∧
        (∀ Q0, Hist adj path pr Q0 (rd σ W) (rd σ (W + n)) (rd σ (W + 2 * n)) (fam cov rep) →
          Hist adj path pr Q0 (rd σ' W) (rd σ' (W + n)) (rd σ' (W + 2 * n)) (fam cov' rep')) ∧
        ((∀ a, W ≤ a → a < W + 3 * n → 0 ≤ σ a) → ∀ a, W ≤ a → a < W + 3 * n → 0 ≤ σ' a)) := by
  have hH := g.base
  have hV := g.bound
  have hxT := u.sub hx
  have hyT := u.sub hy
  have h19 := cn.r19
  have hWlo := wr.lo
  have hWhi := wr.hi
  unfold rmerge
  refine r_seq (r_const (by simp; omega) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update σ 52 1 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 52 → σ1 a = σ a := fun a ha => by rw [hσ1, update_of_ne ha]
  have f1 : RFrame n H0 W T σ σ1 := fun a h1 _ _ _ _ => k1 a (by omega)
  have R1 : RInv n H0 V W pr path σ σ1 cov cov x y :=
    (RInv.start wr cov (fun v hv => g.sub v (u.sub hv))).frame g.sub (fun a ha => k1 a (by omega)) (fun a ha _ => k1 a (by omega))
  have st1 : LState n H0 T pr dep σ1 cov rep (path x y) qc x y cov up rep sz top qc :=
    ⟨u, m.frame g.sub u.sub (le_trans (m.len_le u.sub) g.card_le) hH (k1 41 (by omega))
      (fun a h1 _ _ => k1 a (by omega)), MInv.start _ _ _, List.prefix_refl _, hx, hy,
      by rw [k1 50 (by omega)]; exact h50, by rw [k1 51 (by omega)]; exact h51⟩
  refine r_whileP (fun p τ => RFrame n H0 W T σ τ ∧ ∃ cov' up' rep' sz' top' qc',
      LState n H0 T pr dep τ cov rep (path x y) qc x y cov' up' rep' sz' top' qc' ∧
      cov ⊆ cov' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧
      ((rep x = rep y ∧ cov' = cov ∧ rep' = rep) ∨ rep x ≠ rep y) ∧
      ((τ 52 = 1 ∧ mc n * pot T cov' up' + (2 * fc n + 40) ≤ p) ∨
        (τ 52 = 0 ∧ rep' x = rep' y ∧ mc n * pot T cov' up' ≤ p)) ∧
      RInv n H0 V W pr path σ τ cov cov' x y)
    (mc n * pot T cov up + (2 * fc n + 40)) ?_ ?_ ?_
  · refine ⟨f1, cov, up, rep, sz, top, qc, st1, Finset.Subset.refl _, fun _ _ _ _ h => h, ?_,
      Or.inl ⟨by rw [hσ1, update_self], le_rfl⟩, R1⟩
    by_cases h : rep x = rep y
    · exact Or.inl ⟨h, rfl, rfl⟩
    · exact Or.inr h
  · rintro p τ ⟨fτ, cov', up', rep', sz', top', qc', s, hsub, hco, hstart, hcase, Rτ⟩ hlt
    have cτ : Const n H0 k τ := fτ.const hH wr.lo cn
    have t19 : τ 19 = 0 := cτ.r19
    obtain ⟨h52, hp⟩ : τ 52 = 1 ∧ mc n * pot T cov' up' + (2 * fc n + 40) ≤ p := by
      rcases hcase with h | ⟨h, _⟩
      · exact h
      · rw [t19, h] at hlt; exact absurd hlt (lt_irrefl _)
    unfold rmergeBody
    -- the two finds
    refine r_seq (r_copy ?_)
    rw [s.r50]
    have c2 : Const n H0 k (update τ 42 (x : ℤ)) :=
      cτ.frame (fun a ha => by simp (disch := omega) only [update_of_ne])
    have m2 : UMem n H0 T pr dep (update τ 42 (x : ℤ)) cov' up' sz' top' qc' :=
      s.mem.frame g.sub s.uf.sub (le_trans (s.mem.len_le s.uf.sub) g.card_le) hH
        (by simp (disch := omega) only [update_of_ne])
        (fun a h1 _ _ => by simp (disch := omega) only [update_of_ne])
    refine r_seq (r_mono (find_spec g c2 s.uf m2 s.hx (update_self ..)) ?_)
    rintro t3 σ3 ⟨ht3, h3a, k3⟩
    refine r_seq (r_copy ?_)
    rw [h3a]
    refine r_seq (r_copy ?_)
    have e51 : (update σ3 53 (rep' x : ℤ)) 51 = (y : ℤ) := by
      simp (disch := omega) only [update_of_ne]
      rw [k3 51 (by omega)]
      simp (disch := omega) only [update_of_ne, s.r51]
    rw [e51]
    obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = update (update σ3 53 (rep' x : ℤ)) 42 (y : ℤ) := ⟨_, rfl⟩
    rw [← hσ4]
    have k4 : ∀ a, a < 42 ∨ (48 ≤ a ∧ a ≠ 53) → σ4 a = τ a := by
      intro a ha
      rw [hσ4]
      simp (disch := omega) only [update_of_ne]
      rw [k3 a (by omega)]
      simp (disch := omega) only [update_of_ne]
    have c4 : Const n H0 k σ4 := cτ.frame (fun a ha => k4 a (by omega))
    have m4 : UMem n H0 T pr dep σ4 cov' up' sz' top' qc' :=
      s.mem.frame g.sub s.uf.sub (le_trans (s.mem.len_le s.uf.sub) g.card_le) hH (k4 41 (by omega))
        (fun a h1 _ _ => k4 a (by omega))
    have q42 : σ4 42 = (y : ℤ) := by rw [hσ4, update_self]
    refine r_seq (r_mono (find_spec g c4 s.uf m4 s.hy q42) ?_)
    rintro t5 σ5 ⟨ht5, h5a, k5⟩
    refine r_seq (r_copy ?_)
    rw [h5a]
    obtain ⟨σ6, hσ6⟩ : ∃ σ6, σ6 = update σ5 54 (rep' y : ℤ) := ⟨_, rfl⟩
    rw [← hσ6]
    have k6 : ∀ a, a < 42 ∨ (48 ≤ a ∧ a ≠ 53 ∧ a ≠ 54) → σ6 a = τ a := by
      intro a ha
      rw [hσ6, update_of_ne (by omega), k5 a (by omega), k4 a (by omega)]
    have q53 : σ6 53 = (rep' x : ℤ) := by
      rw [hσ6, update_of_ne (by omega), k5 53 (by omega), hσ4]
      simp (disch := omega) only [update_of_ne, update_self]
    have q54 : σ6 54 = (rep' y : ℤ) := by rw [hσ6, update_self]
    have c6 : Const n H0 k σ6 := cτ.frame (fun a ha => k6 a (by omega))
    have f6 : RFrame n H0 W T τ σ6 := fun a h1 _ _ _ _ => k6 a (by omega)
    have R6 : RInv n H0 V W pr path σ σ6 cov cov' x y :=
      Rτ.frame g.sub (fun a ha => k6 a (by omega)) (fun a ha _ => k6 a (by omega))
    have s6 : LState n H0 T pr dep σ6 cov rep (path x y) qc x y cov' up' rep' sz' top' qc' :=
      ⟨s.uf, s.mem.frame g.sub s.uf.sub (le_trans (s.mem.len_le s.uf.sub) g.card_le) hH
        (k6 41 (by omega)) (fun a h1 _ _ => k6 a (by omega)), s.inv, s.pre, s.hx, s.hy,
        by rw [k6 50 (by omega)]; exact s.r50, by rw [k6 51 (by omega)]; exact s.r51⟩
    have hstep : rep' x ≠ rep' y → Runs V rmstep σ6 (fun t σ' => t ≤ 2 * fc n + 86 ∧
        RFrame n H0 W T σ σ' ∧ ∃ p', (∃ cov'' up'' rep'' sz'' top'' qc'',
          LState n H0 T pr dep σ' cov rep (path x y) qc x y cov'' up'' rep'' sz'' top'' qc'' ∧
          cov ⊆ cov'' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep'' a = rep'' b) ∧
          σ' 52 = 1 ∧ mc n * pot T cov'' up'' + (2 * fc n + 40) ≤ p' ∧
          RInv n H0 V W pr path σ σ' cov cov'' x y) ∧
          p' + mc n ≤ p) := by
      intro hne
      refine r_mono (rmstep_spec g hP c6 hxT hyT s6 R6 hne q53 q54) ?_
      rintro t σ' ⟨ht, f', e52, cov'', up'', rep'', sz'', top'', qc'', s'', hsub', hco', hpot', R''⟩
      refine ⟨ht, (fτ.trans f6).trans f', mc n * pot T cov'' up'' + (2 * fc n + 40),
        ⟨cov'', up'', rep'', sz'', top'', qc'', s'', hsub.trans hsub',
          fun a ha b hb e => hco' a (hsub ha) b (hsub hb) (hco a ha b hb e),
          by rw [e52, k6 52 (by omega)]; exact h52, le_rfl, R''⟩, ?_⟩
      have : mc n * (pot T cov'' up'' + 1) ≤ mc n * pot T cov' up' := Nat.mul_le_mul_left _ hpot'
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hstart' : rep' x ≠ rep' y → (rep x = rep y ∧ cov' = cov ∧ rep' = rep) ∨ rep x ≠ rep y := by
      intro _; exact hstart
    have hne0 : rep' x ≠ rep' y → rep x ≠ rep y := fun h e => h (hco x hx y hy e)
    have cont : rep' x ≠ rep' y → Runs V rmstep σ6 (fun t σ' => ∀ extra ≤ 4,
        ∃ p', (RFrame n H0 W T σ σ' ∧ ∃ cov'' up'' rep'' sz'' top'' qc'',
          LState n H0 T pr dep σ' cov rep (path x y) qc x y cov'' up'' rep'' sz'' top'' qc'' ∧
          cov ⊆ cov'' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep'' a = rep'' b) ∧
          ((rep x = rep y ∧ cov'' = cov ∧ rep'' = rep) ∨ rep x ≠ rep y) ∧
          ((σ' 52 = 1 ∧ mc n * pot T cov'' up'' + (2 * fc n + 40) ≤ p') ∨
            (σ' 52 = 0 ∧ rep'' x = rep'' y ∧ mc n * pot T cov'' up'' ≤ p')) ∧
          RInv n H0 V W pr path σ σ' cov cov'' x y) ∧
          1 + (t3 + (1 + (1 + (t5 + (1 + (t + extra)))))) + 2 + p' ≤ p) := by
      intro hne
      refine r_mono (hstep hne) ?_
      rintro t σ' ⟨ht, f', p', ⟨cov'', up'', rep'', sz'', top'', qc'', s'', a1, a2, a3, a4, R''⟩, hp'⟩
      intro extra he
      refine ⟨p', ⟨f', cov'', up'', rep'', sz'', top'', qc'', s'', a1, a2, Or.inr (hne0 hne),
        Or.inl ⟨a3, a4⟩, R''⟩, ?_⟩
      unfold mc at hp'
      omega
    refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
    · refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
      · have e : rep' x = rep' y := by
          rw [q53, q54] at h1
          rw [q53, q54] at h2
          omega
        refine r_const (by simp) ?_
        have m7 : UMem n H0 T pr dep (update σ6 52 0) cov' up' sz' top' qc' :=
          s6.mem.frame g.sub s.uf.sub (le_trans (s.mem.len_le s.uf.sub) g.card_le) hH
            (by simp (disch := omega) only [update_of_ne])
            (fun a h1 _ _ => by simp (disch := omega) only [update_of_ne])
        refine ⟨mc n * pot T cov' up', ⟨?_, cov', up', rep', sz', top', qc',
          ⟨s.uf, m7, s.inv, s.pre, s.hx, s.hy,
            by simp (disch := omega) only [update_of_ne]; exact s6.r50,
            by simp (disch := omega) only [update_of_ne]; exact s6.r51⟩, hsub, hco, hstart,
          Or.inr ⟨update_self .., e, le_rfl⟩,
          R6.frame g.sub (fun a ha => by simp (disch := omega) only [update_of_ne])
            (fun a ha _ => by simp (disch := omega) only [update_of_ne])⟩, ?_⟩
        · refine (fτ.trans f6).trans (fun a h1 _ _ _ _ => ?_)
          rw [update_of_ne (by omega)]
        · unfold mc fc at *
          omega
      · have hne : rep' x ≠ rep' y := by
          intro e
          rw [q53, q54, e] at h2
          exact h2 le_rfl
        refine r_mono (cont hne) ?_
        intro t σ' h
        have := h 4 le_rfl
        obtain ⟨p', a, b⟩ := this
        exact ⟨p', a, by omega⟩
    · have hne : rep' x ≠ rep' y := by
        intro e
        rw [q53, q54, e] at h1
        exact h1 le_rfl
      refine r_mono (cont hne) ?_
      intro t σ' h
      have := h 4 le_rfl
      obtain ⟨p', a, b⟩ := this
      exact ⟨p', a, by omega⟩
  · rintro t p τ ⟨fτ, cov', up', rep', sz', top', qc', s, hsub, hco, hstart, hcase, Rτ⟩ hnlt ht
    have t19 : τ 19 = 0 := (fτ.const hH wr.lo cn).r19
    rcases hcase with ⟨h, _⟩ | ⟨_, hxy, hp⟩
    · rw [t19, h] at hnlt; exact absurd Int.zero_lt_one hnlt
    have hcongr : ∀ Q0, Hist adj path pr Q0 (rd σ W) (rd σ (W + n)) (rd σ (W + 2 * n))
        (fam cov rep) → Hist adj path pr Q0 (rd τ W) (rd τ (W + n)) (rd τ (W + 2 * n))
          (fam cov rep) := by
      intro Q0 h
      refine h.congr (fun R hR v hv => ?_)
      obtain ⟨hvc, _⟩ := fam_cls hR hv
      exact Rτ.old_rd v hvc
    have main : (cov' = cov ∧ rep' = rep) ∨ (Step adj path (fam cov rep) (fam cov' rep') ∧
        ∀ Q0, Hist adj path pr Q0 (rd σ W) (rd σ (W + n)) (rd σ (W + 2 * n)) (fam cov rep) →
          Hist adj path pr Q0 (rd τ W) (rd τ (W + n)) (rd τ (W + 2 * n)) (fam cov' rep')) := by
      rcases hstart with ⟨_, e1, e2⟩ | hne
      · exact Or.inl ⟨e1, e2⟩
      · refine Or.inr ?_
        have hPx : x ∈ path x y := hP.left x hxT y hyT
        have hPsub : path x y ⊆ cls cov' rep' x := by
          have h1 := s.uf.conn s.hx
          refine hP.min _ (fun w hw => s.uf.sub (mem_cls.1 hw).1) ⟨_, h1.1, h1.2⟩ x
            (self_mem_cls s.hx) y (mem_cls.2 ⟨s.hy, hxy.symm⟩)
        have hfin := s.inv.finish s.hx hPx hPsub s.hy
        have hdiff : cls cov rep x ≠ cls cov rep y := by
          intro e
          have : x ∈ cls cov rep y := e ▸ self_mem_cls hx
          exact hne (mem_cls.1 this).2
        refine ⟨⟨x, y, cls cov rep x, cls cov rep y, mem_fam.2 ⟨x, hx, rfl⟩,
          mem_fam.2 ⟨y, hy, rfl⟩, hdiff, self_mem_cls hx, self_mem_cls hy, hadj, hfin⟩,
          fun Q0 h => ?_⟩
        rw [hfin]
        refine .step _ x y (cls cov rep x) (cls cov rep y) (hcongr Q0 h) (mem_fam.2 ⟨x, hx, rfl⟩)
          (mem_fam.2 ⟨y, hy, rfl⟩) hdiff (self_mem_cls hx) (self_mem_cls hy) hadj
          (fun v hv hn => ?_)
        have hvc' : v ∈ cov' := (mem_cls.1 (hPsub hv)).1
        have hvc : v ∉ cov := fun h => hn _ (mem_fam.2 ⟨v, h, rfl⟩) (self_mem_cls h)
        exact Rτ.new v hvc' hvc
    refine ⟨fτ, cov', up', rep', sz', top', qc', s.uf, s.mem, hsub, s.pre, hco, hxy, ?_, ?_, ?_,
      Rτ.nn⟩
    · rcases main with ⟨e1, e2⟩ | ⟨h, _⟩
      · rw [e1, e2]
      · exact .single h
    · unfold mc at *
      omega
    · intro Q0 h
      rcases main with ⟨e1, e2⟩ | ⟨_, h'⟩
      · rw [e1, e2]; exact hcongr Q0 h
      · exact h' Q0 h

end msec

end MinDegST.Red
end

section
/-! The scan of the queue of covered nodes with the recording merge. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem HistM.frame {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ} {pr : ℕ → ℕ}
    {Q0 : Finset (Finset ℕ)} {n W : ℕ} {σ σ' : Regs} {cov T : Finset ℕ} {rep : ℕ → ℕ}
    (h : HistM adj path pr Q0 n W σ cov rep) (hT : ∀ v ∈ T, v < n) (hc : cov ⊆ T)
    (e : ∀ a, W ≤ a → a < W + 3 * n → σ' a = σ a) : HistM adj path pr Q0 n W σ' cov rep := by
  refine ⟨h.1.congr (fun R hR v hv => ?_), fun a h1 h2 => by rw [e a h1 h2]; exact h.2 a h1 h2⟩
  have := hT v (hc (fam_cls hR hv).1)
  unfold rd
  rw [e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega)]
  exact ⟨rfl, rfl, rfl⟩

theorem WReg.frame {n H0 V W : ℕ} {σ σ' : Regs} (h : WReg n H0 V W σ)
    (e : ∀ a, 100 ≤ a ∧ a ≤ 102 → σ' a = σ a) : WReg n H0 V W σ' :=
  ⟨h.lo, h.hi, by rw [e 100 (by omega)]; exact h.r100, by rw [e 101 (by omega)]; exact h.r101,
    by rw [e 102 (by omega)]; exact h.r102⟩

theorem RPFrame.refl (n H0 W : ℕ) (T : Finset ℕ) (σ : Regs) : RPFrame n H0 W T σ σ :=
  fun _ _ _ _ _ _ => rfl

theorem RPFrame.trans {n H0 W : ℕ} {T : Finset ℕ} {σ σ₁ σ₂ : Regs} (h1 : RPFrame n H0 W T σ σ₁)
    (h2 : RPFrame n H0 W T σ₁ σ₂) : RPFrame n H0 W T σ σ₂ :=
  fun a x y z w u => (h2 a x y z w u).trans (h1 a x y z w u)

theorem RFrame.rpframe {n H0 W : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : RFrame n H0 W T σ σ') :
    RPFrame n H0 W T σ σ' := fun a x y z w u => h a (by omega) y z w u

theorem RPFrame.regs {n H0 W : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : RPFrame n H0 W T σ σ')
    (hH : 128 ≤ H0) (hW : H0 + 15 * n + 8 ≤ W) : ∀ a, 100 ≤ a ∧ a ≤ 102 → σ' a = σ a :=
  fun a ha => h a (by omega) (by omega) (fun v _ => by omega) (by omega) (by omega)

theorem RPFrame.stat {n H0 k j lo hi W : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (f : RPFrame n H0 W T σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (hW : H0 + 15 * n + 8 ≤ W) (hiW : hi ≤ W) : Stat n H0 k j lo hi T adj fl dF σ' := by
  have er : ∀ a, a < 41 → σ' a = σ a := fun a ha =>
    f a (by omega) (by omega) (fun v _ => by omega) (by omega) (by omega)
  have eh : ∀ a, H0 ≤ a → a < H0 + 3 * n → σ' a = σ a := fun a h1 h2 =>
    f a (by omega) (by omega) (fun v hv => by have := hT v hv; omega) (by omega) (by omega)
  have em : ∀ a, lo ≤ a → a < hi → σ' a = σ a := fun a h1 h2 =>
    f a (by omega) (by omega) (fun v hv => by have := hT v hv; omega) (by omega) (by omega)
  refine
    { cn := s.cn.frame (fun a ha => er a (by omega))
      r20 := by rw [er 20 (by omega)]; exact s.r20
      g := fun v hv => ?_
      f := fun v hv => ?_
      d := fun v hv => ?_ }
  · have := hT v hv
    rw [eh _ (by omega) (by omega)]
    exact (s.g v hv).mono le_rfl em
  · have := hT v hv
    rw [eh _ (by omega) (by omega)]
    exact (s.f v hv).mono le_rfl em
  · have := hT v hv
    rw [eh _ (by omega) (by omega)]; exact s.d v hv

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-- The scan of the neighbours of the covered node `u`. -/
theorem rscan_spec {W : ℕ} (hiW : hi ≤ W) (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ)
    (hst : ∀ v < n, σ (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T) {Q0 : Finset (Finset ℕ)}
    {cov0 : Finset ℕ} {up0 rep0 sz0 top0 : ℕ → ℕ} {qc0 : List ℕ}
    (P0 : PState n H0 T pr dep adj path Q0 σ cov0 up0 rep0 sz0 top0 qc0)
    {u : ℕ} (hu : u ∈ cov0) (h72 : σ 72 = (u : ℤ))
    (h73 : LList σ lo hi (σ 73) (adj u)) (wr : WReg n H0 V W σ)
    (hist0 : HistM adj path pr Q0 n W σ cov0 rep0) :
    Runs V (.whilelt 19 73 rscanBody) σ (fun t σ' => RPFrame n H0 W T σ σ' ∧
      σ' 71 = σ 71 ∧ (∀ v < n, σ' (H0 + 3 * n + v) = σ (H0 + 3 * n + v)) ∧
      ∃ cov up rep sz top qc,
        PState n H0 T pr dep adj path Q0 σ' cov up rep sz top qc ∧ cov0 ⊆ cov ∧ qc0 <+: qc ∧
        (∀ a ∈ cov0, ∀ b ∈ cov0, rep0 a = rep0 b → rep a = rep b) ∧
        (∀ w ∈ adj u, w ∈ cov0 → rep u = rep w) ∧
        t + mc n * pot T cov up ≤ mc n * pot T cov0 up0 + (adj u).length * (mc n + 30) + 1 ∧
        HistM adj path pr Q0 n W σ' cov rep) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hhi := M.hi_le
  have huT := P0.uf.sub hu
  have hun := g.sub u huT
  have hWlo := wr.lo
  have hWhi := wr.hi
  refine r_whileP (fun p τ => RPFrame n H0 W T σ τ ∧ (∀ a, a < 41 ∨ a = 71 ∨ a = 72 → τ a = σ a) ∧
      (∀ v < n, τ (H0 + 3 * n + v) = σ (H0 + 3 * n + v)) ∧
      (∀ a, lo ≤ a → a < hi → τ a = σ a) ∧
      ∃ done todo cov up rep sz top qc, adj u = done ++ todo ∧ LList τ lo hi (τ 73) todo ∧
        PState n H0 T pr dep adj path Q0 τ cov up rep sz top qc ∧ cov0 ⊆ cov ∧ qc0 <+: qc ∧
        (∀ a ∈ cov0, ∀ b ∈ cov0, rep0 a = rep0 b → rep a = rep b) ∧
        (∀ w ∈ done, w ∈ cov0 → rep u = rep w) ∧
        todo.length * (mc n + 30) + mc n * pot T cov up ≤ p ∧
        HistM adj path pr Q0 n W τ cov rep)
    ((adj u).length * (mc n + 30) + mc n * pot T cov0 up0) ?_ ?_ ?_
  · refine ⟨RPFrame.refl _ _ _ _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      [], adj u, cov0, up0, rep0, sz0, top0, qc0, rfl, h73, P0, Finset.Subset.refl _,
      List.prefix_refl _, fun _ _ _ _ h => h, by simp, le_rfl, hist0⟩
  · rintro p τ ⟨fc, fr, fst, fheap, done, todo, cov, up, rep, sz, top, qc, hsplit, hl, P, hsub,
      hpre, hco, hdone, hp, hh⟩ hlt
    have wrτ : WReg n H0 V W τ := wr.frame (fc.regs hH hWlo)
    have t19 : τ 19 = 0 := by rw [fr 19 (by omega)]; exact S.cn.r19
    cases todo with
    | nil =>
      simp only [LList] at hl
      rw [t19, hl] at hlt
      exact absurd hlt (lt_irrefl _)
    | cons w rest =>
      obtain ⟨a, ha, hloa, hahi, haw, hrest⟩ := hl
      have hw : w ∈ adj u := by rw [hsplit]; simp
      have hwn := M.adj_lt u huT w hw
      have hsplit' : adj u = (done ++ [w]) ++ rest := by rw [hsplit]; simp
      have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [fr 3 (by omega)]; exact S.cn.r3
      have t8 : τ 8 = ((H0 + 3 * n : ℕ) : ℤ) := by rw [fr 8 (by omega)]; exact S.cn.r8
      have t11 : τ 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [fr 11 (by omega)]; exact S.cn.r11
      have t20 : τ 20 = (j : ℤ) := by rw [fr 20 (by omega)]; exact S.r20
      have t72 : τ 72 = (u : ℤ) := by rw [fr 72 (by omega)]; exact h72
      have est : τ (H0 + 3 * n + w) = σ (H0 + 3 * n + w) := fst w hwn
      -- after the test, `u` and `w` are merged if `w` is covered
      have hif : Runs V (.seq (.load 74 73) <| .seq (.add 75 8 74) <| .seq (.load 76 75) <|
          .ifle 76 20 (.ifle 20 76
            (.seq (.add 75 11 74) <| .seq (.load 76 75) <|
              .ifle 76 19 .skip (.seq (.copy 50 72) <| .seq (.copy 51 74) rmerge)) .skip) .skip) τ
          (fun t σ' => RPFrame n H0 W T τ σ' ∧
            (∀ b, b < 41 ∨ b = 71 ∨ b = 72 ∨ b = 73 → σ' b = τ b) ∧
            (∀ v < n, σ' (H0 + 3 * n + v) = τ (H0 + 3 * n + v)) ∧
            (∀ b, lo ≤ b → b < hi → σ' b = τ b) ∧
            ∃ cov' up' rep' sz' top' qc',
              PState n H0 T pr dep adj path Q0 σ' cov' up' rep' sz' top' qc' ∧ cov ⊆ cov' ∧
              qc <+: qc' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧
              (w ∈ cov0 → rep' u = rep' w) ∧
              t + mc n * pot T cov' up' ≤ mc n * pot T cov up + mc n + 20 ∧
              HistM adj path pr Q0 n W σ' cov' rep') := by
        refine r_seq (r_loadN a (w : ℤ) ha haw ?_)
        refine r_seq (r_addN (H0 + 3 * n) w (by simp (disch := omega) only [update_of_ne, t8])
          (by simp (disch := omega) only [update_self]) (by omega) ?_)
        refine r_seq (r_loadN (H0 + 3 * n + w) (σ (H0 + 3 * n + w)) (update_self ..)
          (by simp (disch := omega) only [update_of_ne, est]) ?_)
        obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update τ 74 (w : ℤ)) 75
            ((H0 + 3 * n + w : ℕ) : ℤ)) 76 (σ (H0 + 3 * n + w)) := ⟨_, rfl⟩
        rw [← hτ1]
        have k1 : ∀ b, b < 74 ∨ 77 ≤ b → τ1 b = τ b := by
          intro b hb
          rw [hτ1]
          simp (disch := omega) only [update_of_ne]
        have q76 : τ1 76 = σ (H0 + 3 * n + w) := by rw [hτ1, update_self]
        have q74 : τ1 74 = (w : ℤ) := by
          rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
        have q20 : τ1 20 = (j : ℤ) := by rw [k1 20 (by omega)]; exact t20
        have c1 : RPFrame n H0 W T τ τ1 := fun b h1 _ _ _ _ => k1 b (by omega)
        have P1 : PState n H0 T pr dep adj path Q0 τ1 cov up rep sz top qc :=
          ⟨P.uf, P.mem.frame g.sub P.uf.sub (le_trans (P.mem.len_le P.uf.sub) hTn) hH
            (k1 41 (by omega)) (fun b h1 _ _ => k1 b (by omega)), P.reach⟩
        -- the case in which nothing is done
        have hnone : (w ∈ cov0 → rep u = rep w) → ∀ (σ' : Regs), (∀ b, b ≠ 75 → b ≠ 76 →
              σ' b = τ1 b) → ∀ t ≤ 20, RPFrame n H0 W T τ σ' ∧
            (∀ b, b < 41 ∨ b = 71 ∨ b = 72 ∨ b = 73 → σ' b = τ b) ∧
            (∀ v < n, σ' (H0 + 3 * n + v) = τ (H0 + 3 * n + v)) ∧
            (∀ b, lo ≤ b → b < hi → σ' b = τ b) ∧
            ∃ cov' up' rep' sz' top' qc',
              PState n H0 T pr dep adj path Q0 σ' cov' up' rep' sz' top' qc' ∧ cov ⊆ cov' ∧
              qc <+: qc' ∧ (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧
              (w ∈ cov0 → rep' u = rep' w) ∧
              t + mc n * pot T cov' up' ≤ mc n * pot T cov up + mc n + 20 ∧
              HistM adj path pr Q0 n W σ' cov' rep' := by
          intro hw0 σ' k' t ht
          have k2 : ∀ b, b < 74 ∨ 77 ≤ b → σ' b = τ b := fun b hb => by
            rw [k' b (by omega) (by omega), k1 b hb]
          refine ⟨fun b h1 _ _ _ _ => k2 b (by omega), fun b hb => k2 b (by omega),
            fun v hv => k2 _ (by omega), fun b h1 h2 => k2 b (by omega), cov, up, rep, sz, top, qc,
            ⟨P.uf, P.mem.frame g.sub P.uf.sub (le_trans (P.mem.len_le P.uf.sub) hTn) hH
              (k2 41 (by omega)) (fun b h1 _ _ => k2 b (by omega)), P.reach⟩,
            Finset.Subset.refl _, List.prefix_refl _, fun _ _ _ _ h => h, hw0, by omega,
            hh.frame g.sub P.uf.sub (fun b h1 h2 => k2 b (by omega))⟩
        have hnotT : σ (H0 + 3 * n + w) ≠ (j : ℤ) → w ∈ cov0 → rep u = rep w := by
          intro h h0
          exact absurd ((hst w hwn).2 (P0.uf.sub h0)) h
        refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
        swap
        · refine r_skip (hnone (hnotT (fun e => ?_)) τ1 (fun _ _ _ => rfl) _ (by omega))
          rw [q76, q20, e] at h1
          exact h1 le_rfl
        refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
        swap
        · refine r_skip (hnone (hnotT (fun e => ?_)) τ1 (fun _ _ _ => rfl) _ (by omega))
          rw [q76, q20, e] at h2
          exact h2 le_rfl
        have hwj : σ (H0 + 3 * n + w) = (j : ℤ) := by
          rw [q76, q20] at h1
          rw [q76, q20] at h2
          omega
        have hwT : w ∈ T := (hst w hwn).1 hwj
        have q11 : τ1 11 = ((H0 + 6 * n : ℕ) : ℤ) := by rw [k1 11 (by omega)]; exact t11
        have q19 : τ1 19 = 0 := by rw [k1 19 (by omega)]; exact t19
        have eup : τ1 (H0 + 6 * n + w) = if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0 :=
          P1.mem.up_mem w hwT
        refine r_seq (r_addN (H0 + 6 * n) w q11 q74 (by omega) ?_)
        refine r_seq (r_loadN (H0 + 6 * n + w) (if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0)
          (update_self ..) (by simp (disch := omega) only [update_of_ne, eup]) ?_)
        obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update (update τ1 75 ((H0 + 6 * n + w : ℕ) : ℤ)) 76
            (if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0) := ⟨_, rfl⟩
        rw [← hτ2]
        have k2 : ∀ b, b ≠ 75 → b ≠ 76 → τ2 b = τ1 b := by
          intro b h1 h2
          rw [hτ2, update_of_ne h2, update_of_ne h1]
        have r76 : τ2 76 = if w ∈ cov then ((up w + 1 : ℕ) : ℤ) else 0 := by rw [hτ2, update_self]
        have r19 : τ2 19 = 0 := by rw [k2 19 (by omega) (by omega)]; exact q19
        refine r_ifle (fun h3 => ?_) (fun h3 => ?_)
        · have hwc : w ∉ cov := by
            intro h
            rw [r76, r19, if_pos h] at h3
            omega
          exact r_skip (hnone (fun h0 => absurd (hsub h0) hwc) τ2 k2 _ (by omega))
        have hwc : w ∈ cov := by
          by_contra h
          rw [r76, r19, if_neg h] at h3
          exact h3 le_rfl
        refine r_seq (r_copy ?_)
        refine r_seq (r_copy ?_)
        have r72 : τ2 72 = (u : ℤ) := by
          rw [k2 72 (by omega) (by omega), k1 72 (by omega)]; exact t72
        have r74 : (update τ2 50 (τ2 72)) 74 = (w : ℤ) := by
          rw [update_of_ne (by omega), k2 74 (by omega) (by omega)]; exact q74
        rw [r74, r72]
        obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update τ2 50 (u : ℤ)) 51 (w : ℤ) := ⟨_, rfl⟩
        rw [← hτ3]
        have k3 : ∀ b, b < 50 ∨ (52 ≤ b ∧ b < 74) ∨ 77 ≤ b → τ3 b = τ b := by
          intro b hb
          rw [hτ3, update_of_ne (by omega), update_of_ne (by omega), k2 b (by omega) (by omega),
            k1 b (by omega)]
        have c3 : Const n H0 k τ3 :=
          S.cn.frame (fun b hb => by rw [k3 b (by omega), fr b (by omega)])
        have m3 : UMem n H0 T pr dep τ3 cov up sz top qc :=
          P.mem.frame g.sub P.uf.sub (le_trans (P.mem.len_le P.uf.sub) hTn) hH
            (k3 41 (by omega)) (fun b h1 _ _ => k3 b (by omega))
        have f13 : RPFrame n H0 W T τ τ3 := by
          intro b h1 _ _ _ _
          by_cases hb : b = 50 ∨ b = 51 ∨ b = 74 ∨ b = 75 ∨ b = 76
          · omega
          · exact k3 b (by omega)
        have wr3 : WReg n H0 V W τ3 := wrτ.frame (fun b hb => k3 b (by omega))
        have hh3 : HistM adj path pr Q0 n W τ3 cov rep :=
          hh.frame g.sub P.uf.sub (fun b h1 h2 => k3 b (by omega))
        refine r_mono (rmerge_spec (W := W) g M.path c3 P.uf m3 (hsub hu) hwc hw
          (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self])
          (by rw [hτ3, update_self]) wr3) ?_
        rintro t σ' ⟨f', cov', up', rep', sz', top', qc', u', m', hs', hp', hco', hxy, hreach, ht,
          hhist, hnn⟩
        have hk : ∀ b, b < 41 ∨ b = 71 ∨ b = 72 ∨ b = 73 → σ' b = τ b := by
          intro b hb
          rw [f' b (by omega) (by omega) (fun v _ => by omega) (by omega) (by omega),
            k3 b (by omega)]
        refine ⟨f13.trans f'.rpframe, hk, ?_, ?_, cov', up', rep', sz', top', qc',
          ⟨u', m', P.reach.trans hreach⟩, hs', hp', hco', fun _ => hxy, by omega,
          hhist Q0 hh3.1, hnn hh3.2⟩
        · intro v hv
          rw [f' _ (by omega) (by omega) (fun x hx => by have := g.sub x hx; omega) (by omega)
            (by omega)]
          exact k3 _ (by omega)
        · intro b h1 h2
          rw [f' _ (by omega) (by omega) (fun x hx => by have := g.sub x hx; omega) (by omega)
            (by omega)]
          exact k3 _ (by omega)
      unfold rscanBody
      have four : ∀ (a b c d e : Stmt) (σ : Regs) (R : ℕ → Regs → Prop),
          Runs V (.seq a (.seq b (.seq c d))) σ (fun k1 σ1 => Runs V e σ1
            (fun k2 σ2 => R (k1 + k2) σ2)) → Runs V (.seq a (.seq b (.seq c (.seq d e)))) σ R := by
        intro a b c d e σ R h
        have h' := r_seq (Q := R) h
        replace h' := r_assoc h'
        obtain ⟨k, σ', ex, hR⟩ := h'
        cases ex with
        | seq _ _ _ _ _ k1 k2 h1 h2 =>
          replace h2 := r_assoc (Q := fun t s => R (k1 + t) s) ⟨k2, _, h2, hR⟩
          obtain ⟨k3, s3, ex3, hR3⟩ := h2
          cases ex3 with
          | seq _ _ _ _ _ k4 k5 h4 h5 =>
            replace h5 := r_assoc (Q := fun t s => R (k1 + (k4 + t)) s) ⟨k5, _, h5, hR3⟩
            obtain ⟨k6, s6, ex6, hR6⟩ := h5
            exact ⟨_, _, .seq _ _ _ _ _ _ _ h1 (.seq _ _ _ _ _ _ _ h4 ex6), hR6⟩
      refine four _ _ _ _ _ _ _ (r_mono hif ?_)
      rintro t σ' ⟨fc', hk, hst', hheap', cov', up', rep', sz', top', qc', P', hs', hp', hco',
        hw', ht, hh'⟩
      have s73 : σ' 73 = (a : ℤ) := by rw [hk 73 (by omega)]; exact ha
      have s3 : σ' 3 = ((1 : ℕ) : ℤ) := by rw [hk 3 (by omega)]; exact t3
      refine r_seq (r_addN a 1 s73 s3 (by omega) ?_)
      refine r_loadN (a + 1) (σ' (a + 1)) (update_self ..)
        (by simp (disch := omega) only [update_of_ne]) ?_
      obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = update (update σ' 75 ((a + 1 : ℕ) : ℤ)) 73 (σ' (a + 1)) :=
        ⟨_, rfl⟩
      rw [← hσ2]
      have k2 : ∀ b, b ≠ 75 → b ≠ 73 → σ2 b = σ' b := by
        intro b h1 h2
        rw [hσ2, update_of_ne h2, update_of_ne h1]
      have f2 : RPFrame n H0 W T σ' σ2 := fun b h1 _ _ _ _ => k2 b (by omega) (by omega)
      have P2 : PState n H0 T pr dep adj path Q0 σ2 cov' up' rep' sz' top' qc' :=
        ⟨P'.uf, P'.mem.frame g.sub P'.uf.sub (le_trans (P'.mem.len_le P'.uf.sub) hTn) hH
          (k2 41 (by omega) (by omega)) (fun b h1 _ _ => k2 b (by omega) (by omega)), P'.reach⟩
      refine ⟨rest.length * (mc n + 30) + mc n * pot T cov' up',
        ⟨(fc.trans fc').trans f2, ?_, ?_, ?_, done ++ [w], rest, cov',
          up', rep', sz', top', qc', hsplit', ?_, P2, hsub.trans hs', hpre.trans hp', ?_, ?_,
          le_rfl, hh'.frame g.sub P'.uf.sub (fun b h1 h2 => k2 b (by omega) (by omega))⟩, ?_⟩
      · intro b hb
        rw [k2 b (by omega) (by omega), hk b (by omega)]; exact fr b hb
      · intro v hv
        rw [k2 _ (by omega) (by omega), hst' v hv]; exact fst v hv
      · intro b h1 h2
        rw [k2 b (by omega) (by omega), hheap' b h1 h2]; exact fheap b h1 h2
      · have e73 : σ2 73 = σ' (a + 1) := by rw [hσ2, update_self]
        rw [e73, hheap' (a + 1) (by omega) (by omega)]
        refine hrest.mono le_rfl (fun b h1 h2 => ?_)
        rw [k2 b (by omega) (by omega), hheap' b h1 h2]
      · intro x hx y hy e
        exact hco' x (hsub hx) y (hsub hy) (hco x hx y hy e)
      · intro x hx h0
        rcases List.mem_append.1 hx with hx | hx
        · exact hco' u (hsub hu) x (hsub h0) (hdone x hx h0)
        · rw [List.mem_singleton] at hx
          subst hx
          exact hw' h0
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hp
        omega
  · rintro t p τ ⟨fc, fr, fst, fheap, done, todo, cov, up, rep, sz, top, qc, hsplit, hl, P, hsub,
      hpre, hco, hdone, hp, hh⟩ hnlt ht
    have t19 : τ 19 = 0 := by rw [fr 19 (by omega)]; exact S.cn.r19
    cases todo with
    | nil =>
      rw [List.append_nil] at hsplit
      refine ⟨fc, fr 71 (by omega), fst, cov, up, rep, sz, top, qc, P, hsub, hpre, hco, ?_, ?_,
        hh⟩
      · intro w hw
        exact hdone w (hsplit ▸ hw)
      · omega
    | cons w rest =>
      obtain ⟨a, ha, hloa, _⟩ := hl
      rw [t19, ha] at hnlt
      exact absurd (show (0 : ℤ) < (a : ℤ) by omega) hnlt

theorem chk_rprocess_spec {W : ℕ} (hiW : hi ≤ W) (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ)
    (hst : ∀ v < n, σ (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T) {Q0 : Finset (Finset ℕ)}
    {cov0 : Finset ℕ} {up0 rep0 sz0 top0 : ℕ → ℕ} {qc0 : List ℕ}
    (P0 : PState n H0 T pr dep adj path Q0 σ cov0 up0 rep0 sz0 top0 qc0) (wr : WReg n H0 V W σ)
    (hist0 : HistM adj path pr Q0 n W σ cov0 rep0) :
    Runs V rprocess σ (fun t σ' => t ≤ (∑ v ∈ T, pw n adj v) + 2 * T.card * mc n + 5 ∧
      RPFrame n H0 W T σ σ' ∧ ∃ cov up rep sz top qc,
        PState n H0 T pr dep adj path Q0 σ' cov up rep sz top qc ∧
        Outcome adj path Q0 (fam cov rep) ∧ HistM adj path pr Q0 n W σ' cov rep) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hhi := M.hi_le
  have hWlo := wr.lo
  have hWhi := wr.hi
  unfold rprocess
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update σ 71 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 71 → σ1 a = σ a := fun a ha => by rw [hσ1, update_of_ne ha]
  have f1 : RPFrame n H0 W T σ σ1 := fun a h1 _ _ _ _ => k1 a (by omega)
  have P1 : PState n H0 T pr dep adj path Q0 σ1 cov0 up0 rep0 sz0 top0 qc0 :=
    ⟨P0.uf, P0.mem.frame g.sub P0.uf.sub (le_trans (P0.mem.len_le P0.uf.sub) hTn) hH
      (k1 41 (by omega)) (fun a h1 _ _ => k1 a (by omega)), P0.reach⟩
  refine r_whileP (fun p τ => RPFrame n H0 W T σ τ ∧
      (∀ v < n, τ (H0 + 3 * n + v) = σ (H0 + 3 * n + v)) ∧ ∃ (h : ℕ) (cov : Finset ℕ) (up rep sz top : ℕ → ℕ) (qc : List ℕ),
        τ 71 = (h : ℤ) ∧ h ≤ qc.length ∧
        PState n H0 T pr dep adj path Q0 τ cov up rep sz top qc ∧
        (∀ u ∈ qc.take h, ∀ w ∈ adj u, w ∈ qc.take h → rep u = rep w) ∧
        (∑ v ∈ T \ (qc.take h).toFinset, pw n adj v) + mc n * pot T cov up ≤ p ∧
        HistM adj path pr Q0 n W τ cov rep)
    ((∑ v ∈ T, pw n adj v) + mc n * pot T cov0 up0) ?_ ?_ ?_
  · refine ⟨f1, fun v _ => k1 _ (by omega), 0, cov0, up0, rep0, sz0, top0, qc0,
      by rw [hσ1, update_self]; simp, by omega, P1, by simp, by simp,
      hist0.frame g.sub P0.uf.sub (fun a h1 h2 => k1 a (by omega))⟩
  · rintro p τ ⟨fc, fstamp, h, cov, up, rep, sz, top, qc, h71, hh, P, hdone, hp, hhist⟩ hlt
    have Sτ := fc.stat S g.sub hH hlo hWlo hiW
    have wrτ : WReg n H0 V W τ := wr.frame (fc.regs hH hWlo)
    have t41 : τ 41 = (qc.length : ℤ) := P.mem.tail
    have hhlt : h < qc.length := by
      rw [h71, t41] at hlt; exact_mod_cast hlt
    obtain ⟨u, hu⟩ : ∃ u, u = qc[h]'hhlt := ⟨_, rfl⟩
    have huq : u ∈ qc := hu ▸ List.getElem_mem hhlt
    have huc := (P.mem.q_set u).1 huq
    have huT := P.uf.sub huc
    have hun := g.sub u huT
    have hqlen := le_trans (P.mem.len_le P.uf.sub) hTn
    have t15 : τ 15 = ((H0 + 10 * n : ℕ) : ℤ) := Sτ.cn.r15
    have t5 : τ 5 = (H0 : ℤ) := Sτ.cn.r5
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := Sτ.cn.r3
    have eq : τ (H0 + 10 * n + h) = (u : ℤ) := by rw [P.mem.q_mem h hhlt, hu]
    unfold rprocBody
    refine r_seq (r_addN (H0 + 10 * n) h t15 h71 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 10 * n + h) (u : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN H0 u (by simp (disch := omega) only [update_of_ne, t5])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + u) (τ (H0 + u)) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update τ 72 ((H0 + 10 * n + h : ℕ) : ℤ))
        72 (u : ℤ)) 73 ((H0 + u : ℕ) : ℤ)) 73 (τ (H0 + u)) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a ≠ 72 → a ≠ 73 → τ1 a = τ a := by
      intro a h1 h2
      rw [hτ1]
      simp only [update_of_ne h1, update_of_ne h2]
    have c1 : RPFrame n H0 W T τ τ1 := fun a h1 _ _ _ _ => e1 a (by omega) (by omega)
    have S1 := c1.stat Sτ g.sub hH hlo hWlo hiW
    have P1' : PState n H0 T pr dep adj path Q0 τ1 cov up rep sz top qc :=
      ⟨P.uf, P.mem.frame g.sub P.uf.sub hqlen hH (e1 41 (by omega) (by omega))
        (fun a h1 _ _ => e1 a (by omega) (by omega)), P.reach⟩
    have q72 : τ1 72 = (u : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q73 : LList τ1 lo hi (τ1 73) (adj u) := by
      have : τ1 73 = τ1 (H0 + u) := by
        rw [e1 (H0 + u) (by omega) (by omega), hτ1, update_self]
      rw [this]; exact S1.g u huT
    have hst1 : ∀ v < n, τ1 (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T := by
      intro v hv
      have : τ1 (H0 + 3 * n + v) = σ (H0 + 3 * n + v) := by
        rw [e1 _ (by omega) (by omega)]
        exact fstamp v hv
      rw [this]; exact hst v hv
    have wr1 : WReg n H0 V W τ1 := wrτ.frame (fun a ha => e1 a (by omega) (by omega))
    have hh1 : HistM adj path pr Q0 n W τ1 cov rep :=
      hhist.frame g.sub P.uf.sub (fun a h1 h2 => e1 a (by omega) (by omega))
    refine r_seq (r_mono (rscan_spec hiW M S1 hst1 P1' huc q72 q73 wr1 hh1) ?_)
    rintro t σ' ⟨fs, e71, est, cov', up', rep', sz', top', qc', P', hsub, hpre, hco, hall, ht,
      hh'⟩
    have s71 : σ' 71 = (h : ℤ) := by rw [e71, e1 71 (by omega) (by omega)]; exact h71
    have S' := fs.stat S1 g.sub hH hlo hWlo hiW
    refine r_addN h 1 s71 S'.cn.r3 (by have := hhlt; omega) ?_
    have f2 : RPFrame n H0 W T σ' (update σ' 71 ((h + 1 : ℕ) : ℤ)) :=
      fun a h1 _ _ _ _ => update_of_ne (by omega) ..
    have hqlen' := le_trans (P'.mem.len_le P'.uf.sub) hTn
    have hhlt' : h < qc'.length := lt_of_lt_of_le hhlt hpre.length_le
    have htk : qc'.take h = qc.take h := by
      obtain ⟨ext, he⟩ := hpre
      rw [← he, List.take_append_of_le_length (by omega)]
    have hu' : qc'[h]'hhlt' = u := by
      rw [hu]
      exact (List.IsPrefix.getElem hpre hhlt).symm
    have htake : qc'.take (h + 1) = qc.take h ++ [u] := by
      rw [List.take_succ_eq_append_getElem hhlt', htk, hu']
    have hunot : u ∉ qc.take h := by
      have hnd := P.mem.q_nodup
      rw [← List.take_append_drop h qc, List.nodup_append] at hnd
      intro hm
      refine hnd.2.2 u hm u ?_ rfl
      rw [List.drop_eq_getElem_cons hhlt, ← hu]; exact List.mem_cons_self
    have hmemcov : ∀ a ∈ qc.take h ++ [u], a ∈ cov := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact (P.mem.q_set a).1 (List.mem_of_mem_take ha)
      · rw [List.mem_singleton] at ha
        rw [ha]; exact huc
    refine ⟨(∑ v ∈ T \ (qc'.take (h + 1)).toFinset, pw n adj v) + mc n * pot T cov' up',
      ⟨((fc.trans c1).trans fs).trans f2, fun v hv => by
          rw [update_of_ne (by omega), est v hv, e1 _ (by omega) (by omega)]
          exact fstamp v hv, h + 1, cov', up', rep',
        sz', top', qc', update_self .., by omega,
        ⟨P'.uf, P'.mem.frame g.sub P'.uf.sub hqlen' hH (by rw [update_of_ne (by omega)])
          (fun a h1 _ _ => by rw [update_of_ne (by omega)]), P'.reach⟩, ?_, le_rfl,
        hh'.frame g.sub P'.uf.sub (fun a h1 h2 => update_of_ne (by omega) ..)⟩, ?_⟩
    · rw [htake]
      intro a ha w haw hw
      have hac := hmemcov a ha
      have hwc := hmemcov w hw
      rcases List.mem_append.1 ha with ha' | ha'
      · rcases List.mem_append.1 hw with hw' | hw'
        · exact hco a hac w hwc (hdone a ha' w haw hw')
        · rw [List.mem_singleton] at hw'
          rw [hw'] at haw ⊢
          have hau : a ∈ adj u := M.adj_symm a (P.uf.sub hac) u huT haw
          exact (hall a hau hac).symm
      · rw [List.mem_singleton] at ha'
        rw [ha'] at haw ⊢
        exact hall w haw hwc
    · have e : T \ (qc.take h).toFinset = insert u (T \ (qc'.take (h + 1)).toFinset) := by
        rw [htake]
        ext w
        simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hw : w = u
          · exact Or.inl hw
          · exact Or.inr ⟨h1, fun h => h.elim h2 hw⟩
        · rintro (hw | ⟨h1, h2⟩)
          · rw [hw]; exact ⟨huT, hunot⟩
          · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      have hnot : u ∉ T \ (qc'.take (h + 1)).toFinset := by
        rw [htake]; simp
      rw [e, Finset.sum_insert hnot] at hp
      unfold pw at hp ⊢
      omega
  · rintro t p τ ⟨fc, fstamp, h, cov, up, rep, sz, top, qc, h71, hh, P, hdone, hp, hhist⟩ hnlt ht
    have t41 : τ 41 = (qc.length : ℤ) := P.mem.tail
    have hhe : h = qc.length := by
      rw [h71, t41] at hnlt
      have : ¬ h < qc.length := by exact_mod_cast hnlt
      omega
    refine ⟨?_, fc, cov, up, rep, sz, top, qc, P, ⟨P.reach, ?_⟩, hhist⟩
    · have h1 := Nat.mul_le_mul_left (mc n) (pot_le T cov0 up0 P0.uf.sub)
      have e : mc n * (2 * T.card) = 2 * T.card * mc n := Nat.mul_comm _ _
      omega
    · intro x y R1 R2 h1 h2 hx hy hadj
      obtain ⟨hxc, ex⟩ := fam_cls h1 hx
      obtain ⟨hyc, ey⟩ := fam_cls h2 hy
      have hq : ∀ v ∈ cov, v ∈ qc.take h := by
        intro v hv
        rw [hhe, List.take_length]
        exact (P.mem.q_set v).2 hv
      have := hdone x (hq x hxc) y hadj (hq y hyc)
      rw [← ex, ← ey]
      exact cls_congr this


end

end MinDegST.Red
end

theorem solution : type_of% @MinDegST.Red.chk_rprocess_spec := @MinDegST.Red.chk_rprocess_spec
