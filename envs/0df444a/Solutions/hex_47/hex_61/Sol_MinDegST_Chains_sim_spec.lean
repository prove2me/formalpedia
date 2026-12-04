-- Prove2me | solution 1 for MinDegST.Chains.sim_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T22:57:47.37466+00:00
-- url     : https://prove2.me/submissions/8d055073-fc82-4930-b9a7-e73721b4c881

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

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_div {d a b : ℕ} (hv : (σ a / σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a / σ b))) :
    Runs V (.div d a b) σ Q := ⟨1, _, .div d a b σ hv, h⟩

theorem r_mod {d a b : ℕ} (hv : (σ a % σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a % σ b))) :
    Runs V (.mod d a b) σ Q := ⟨1, _, .mod d a b σ hv, h⟩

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

namespace MinDegST.Sim

open MinDegST.RAM Function

/-! ## The translation -/

/-! ## Correctness -/

/-- The registers `σ` represent the emulated state `s` (memory base `b`, bound `V`, clock `c`),
relative to the registers `σ0` outside the scratch registers and the emulated block. -/
structure Rep (R b V : ℕ) (σ0 : Regs) (c : ℕ) (s : St) (σ : Regs) : Prop where
  hB : σ R = b
  hZ : σ (R+1) = 0
  hO : σ (R+2) = 1
  hV : σ (R+6) = V
  hNV : σ (R+7) = -(V:ℤ)
  hC : σ (R+5) = c
  hmem : ∀ j ≤ V, σ (b + j) = s.mem j
  hbd : ∀ j, (s.mem j).natAbs ≤ V
  hframe : ∀ x, (x < R+1 ∨ (R+16 ≤ x ∧ x < b) ∨ b + V < x) → σ x = σ0 x

/-- Representation with program counter and running status. -/
structure Run (R b V : ℕ) (σ0 : Regs) (c : ℕ) (s : St) (σ : Regs) : Prop extends
    Rep R b V σ0 c s σ where
  hpc : σ (R+3) = s.pc
  hst : σ (R+4) = 0

section
variable {R b V Vo : ℕ} {σ0 : Regs}

/-- Updating a scratch register that the representation does not read. -/
lemma Rep.scratch {c : ℕ} {s : St} {σ : Regs} (h : Rep R b V σ0 c s σ) (hb : R + 16 ≤ b)
    {x : ℕ} (v : ℤ) (hx : x = R+3 ∨ x = R+4 ∨ (R+8 ≤ x ∧ x < R+16)) :
    Rep R b V σ0 c s (update σ x v) := by
  have ne : ∀ y, y ≠ x → update σ x v y = σ y := fun y hy => update_of_ne hy _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hbd, ?_⟩
  · rw [ne _ (by omega)]; exact h.hB
  · rw [ne _ (by omega)]; exact h.hZ
  · rw [ne _ (by omega)]; exact h.hO
  · rw [ne _ (by omega)]; exact h.hV
  · rw [ne _ (by omega)]; exact h.hNV
  · rw [ne _ (by omega)]; exact h.hC
  · intro j hj; rw [ne _ (by omega)]; exact h.hmem j hj
  · intro y hy; rw [ne _ (by omega)]; exact h.hframe y hy

/-- Reading an emulated register into a scratch register. -/
lemma r_rd {c : ℕ} {s : St} {σ : Regs} {x d : ℕ} {Q : ℕ → Regs → Prop} (h : Rep R b V σ0 c s σ)
    (hb : R + 16 ≤ b) (hVo : b + V ≤ Vo) (hd : d ≤ V)
    (hQ : Q 3 (update (update (update σ (R+8) (d:ℤ)) (R+8) ((b+d : ℕ):ℤ)) x (s.mem d))) :
    Runs Vo (rd R x d) σ Q := by
  refine r_seq (r_constN d (by omega) ?_)
  refine r_seq (r_addN b d ?_ ?_ (by omega) ?_)
  · rw [update_of_ne (by omega)]; exact h.hB
  · simp
  refine r_loadN (b+d) (s.mem d) (by simp) ?_ hQ
  rw [update_of_ne (by omega), update_of_ne (by omega)]
  exact h.hmem d hd

/-- What a single instruction body achieves: it either performs the step or reports a value out
of bounds. -/
def Done (R b V : ℕ) (σ0 : Regs) (c : ℕ) (s' : St) (k : ℕ) (σ' : Regs) : Prop :=
  k ≤ 40 ∧
    ((Run R b V σ0 c s' σ' ∧ ∀ j, (s'.mem j).natAbs ≤ V) ∨
     (σ' (R+4) = 2 ∧ σ' (R+2) = 1 ∧ (¬ ∀ j, (s'.mem j).natAbs ≤ V) ∧
        ∀ x, (x < R+1 ∨ (R+16 ≤ x ∧ x < b) ∨ b + V < x) → σ' x = σ0 x))

lemma r_wrb {c : ℕ} {s : St} {σ : Regs} {d : ℕ} {v : ℤ} {Q : ℕ → Regs → Prop}
    (h : Rep R b V σ0 c s σ) (hb : R + 16 ≤ b) (hVo : b + V ≤ Vo) (hd : d ≤ V)
    (hpc : σ (R+3) = s.pc) (hpcV : s.pc + 1 ≤ V) (hst : σ (R+4) = 0) (hres : σ (R+14) = v)
    (hQ : ∀ k σ', k ≤ 6 →
      ((Run R b V σ0 c (s.set d v) σ' ∧ ∀ j, ((s.set d v).mem j).natAbs ≤ V) ∨
       (σ' (R+4) = 2 ∧ σ' (R+2) = 1 ∧ (¬ ∀ j, ((s.set d v).mem j).natAbs ≤ V) ∧
          ∀ x, (x < R+1 ∨ (R+16 ≤ x ∧ x < b) ∨ b + V < x) → σ' x = σ0 x)) → Q k σ') :
    Runs Vo (wrb R d) σ Q := by
  have hfail : (¬ v.natAbs ≤ V) →
      Runs Vo (fail R) σ (fun k σ' => k ≤ 1 ∧ σ' (R+4) = 2 ∧ σ' (R+2) = 1 ∧
        (¬ ∀ j, ((s.set d v).mem j).natAbs ≤ V) ∧
        ∀ x, (x < R+1 ∨ (R+16 ≤ x ∧ x < b) ∨ b + V < x) → σ' x = σ0 x) := by
    intro hv
    refine r_const (show (2:ℤ).natAbs ≤ Vo by simp; omega)
      ⟨le_rfl, by simp, by rw [update_of_ne (by omega)]; exact h.hO, ?_, ?_⟩
    · intro hall
      have := hall d
      simp [St.set] at this
      exact hv this
    · intro x hx
      rw [update_of_ne (by omega)]; exact h.hframe x hx
  refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
  · rw [h.hNV, hres] at h1
    refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
    · rw [hres, h.hV] at h2
      have hv : v.natAbs ≤ V := by omega
      refine r_seq (r_constN d (by omega) ?_)
      refine r_seq (r_addN b d ?_ ?_ (by omega) ?_)
      · rw [update_of_ne (by omega)]; exact h.hB
      · simp
      refine r_seq (r_storeN (b+d) v (by simp) ?_ ?_)
      · rw [update_of_ne (by omega), update_of_ne (by omega)]; exact hres
      have eP : ∀ w w' : ℤ, update (update (update σ (R+8) w) (R+8) w') (b+d) v (R+3)
          = (s.pc : ℤ) := by
        intro w w'
        rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]; exact hpc
      have eO : ∀ w w' : ℤ, update (update (update σ (R+8) w) (R+8) w') (b+d) v (R+2)
          = ((1:ℕ) : ℤ) := by
        intro w w'
        rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]; exact h.hO
      refine r_addN s.pc 1 (eP _ _) (eO _ _) (by omega) ?_
      refine hQ _ _ (by omega) (Or.inl ?_)
      have hall : ∀ j, ((s.set d v).mem j).natAbs ≤ V := by
        intro j
        simp only [St.set, update_apply]
        split_ifs
        · exact hv
        · exact h.hbd j
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hall, ?_⟩, ?_, ?_⟩, hall⟩
      iterate 6
        · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
            update_of_ne (by omega)]
          first | exact h.hB | exact h.hZ | exact h.hO | exact h.hV | exact h.hNV | exact h.hC
      · intro j hj
        rw [update_of_ne (by omega)]
        simp only [St.set]
        by_cases e : j = d
        · subst e; simp
        · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
            update_of_ne e]
          exact h.hmem j hj
      · intro x hx
        rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
          update_of_ne (by omega)]
        exact h.hframe x hx
      · simp [St.set]
      · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
          update_of_ne (by omega)]
        exact hst
    · rw [hres, h.hV] at h2
      refine r_mono (hfail (by omega)) ?_
      rintro k σ' ⟨hk, h3⟩
      exact hQ _ _ (by omega) (Or.inr h3)
  · rw [h.hNV, hres] at h1
    refine r_mono (hfail (by omega)) ?_
    rintro k σ' ⟨hk, h3⟩
    exact hQ _ _ (by omega) (Or.inr h3)

/-- Facts about registers after a read into a scratch register. -/
lemma Rep.rd {c : ℕ} {s : St} {σ : Regs} (h : Rep R b V σ0 c s σ) (hb : R + 16 ≤ b)
    {x : ℕ} (hx : R+8 ≤ x ∧ x < R+16) (w w' v : ℤ) :
    Rep R b V σ0 c s (update (update (update σ (R+8) w) (R+8) w') x v) :=
  ((h.scratch hb _ (Or.inr (Or.inr ⟨le_rfl, by omega⟩))).scratch hb _
    (Or.inr (Or.inr ⟨le_rfl, by omega⟩))).scratch hb _ (Or.inr (Or.inr hx))

/-- Binary operations. -/
lemma r_bin {c : ℕ} {s : St} {σ : Regs} {d a a' : ℕ} {ins : Stmt} {v : ℤ}
    (h : Run R b V σ0 c s σ) (hb : R + 16 ≤ b) (hVo : b + V ≤ Vo) (hd : d ≤ V) (ha : a ≤ V)
    (ha' : a' ≤ V) (hpcV : s.pc + 1 ≤ V)
    (hins : ∀ τ : Regs, τ (R+11) = s.mem a → τ (R+12) = s.mem a' →
      ∀ Q : ℕ → Regs → Prop, Q 1 (update τ (R+14) v) → Runs Vo ins τ Q) :
    Runs Vo (.seq (rd R (R+11) a) (.seq (rd R (R+12) a') (.seq ins (wrb R d)))) σ
      (Done R b V σ0 c (s.set d v)) := by
  refine r_seq (r_rd h.toRep hb hVo ha ?_)
  have h1 := h.toRep.rd hb (x := R+11) (by omega) (a:ℤ) ((b+a : ℕ):ℤ) (s.mem a)
  refine r_seq (r_rd h1 hb hVo ha' ?_)
  have h2 := h1.rd hb (x := R+12) (by omega) (a':ℤ) ((b+a' : ℕ):ℤ) (s.mem a')
  refine r_seq (hins _ ?_ ?_ _ ?_)
  · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]; simp
  · simp
  have h3 := h2.scratch hb (x := R+14) v (Or.inr (Or.inr (by omega)))
  refine r_wrb (v := v) h3 hb hVo hd ?_ hpcV ?_ (update_self _ _ _) ?_
  · simp only [update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
    exact h.hpc
  · simp only [update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
    exact h.hst
  · intro k σ' hk hp
    exact ⟨by omega, hp⟩

end

section
variable {R b V Vo : ℕ} {σ0 : Regs} {P : List Op}

/-- Updating an emulated register (relative to a representation). -/
lemma Rep.write {c : ℕ} {s : St} {σ : Regs} (h : Rep R b V σ0 c s σ) (hb : R + 16 ≤ b)
    {d : ℕ} (hd : d ≤ V) {v : ℤ} (hv : v.natAbs ≤ V) (pc : ℕ) :
    Rep R b V σ0 c ⟨pc, update s.mem d v⟩ (update σ (b+d) v) := by
  have ne : ∀ y, y ≠ b + d → update σ (b+d) v y = σ y := fun y hy => update_of_ne hy _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ne _ (by omega)]; exact h.hB
  · rw [ne _ (by omega)]; exact h.hZ
  · rw [ne _ (by omega)]; exact h.hO
  · rw [ne _ (by omega)]; exact h.hV
  · rw [ne _ (by omega)]; exact h.hNV
  · rw [ne _ (by omega)]; exact h.hC
  · intro j hj
    dsimp only
    by_cases e : j = d
    · subst e; simp
    · rw [ne _ (by omega), update_of_ne e]; exact h.hmem j hj
  · intro j
    dsimp only
    rw [update_apply]
    split_ifs
    · exact hv
    · exact h.hbd j
  · intro y hy; rw [ne _ (by omega)]; exact h.hframe y hy

/-- Advance the program counter. -/
lemma r_next {c : ℕ} {s s' : St} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h : Rep R b V σ0 c s' σ) (hb : R + 16 ≤ b) (hpc : σ (R+3) = s.pc) (hst : σ (R+4) = 0)
    (hpc' : s'.pc = s.pc + 1) (hV : s.pc + 1 ≤ Vo)
    (hQ : ∀ σ', Run R b V σ0 c s' σ' → Q 1 σ') :
    Runs Vo (.add (R+3) (R+3) (R+2)) σ Q := by
  refine r_addN s.pc 1 hpc h.hO hV (hQ _ ?_)
  refine ⟨h.scratch hb _ (Or.inl rfl), ?_, ?_⟩
  · simp [hpc']
  · rw [update_of_ne (by omega)]; exact hst

lemma r_addr {c : ℕ} {s : St} {σ : Regs} {x : ℤ} {Q : ℕ → Regs → Prop}
    (h : Rep R b V σ0 c s σ) (hb : R + 16 ≤ b) (hx : σ (R+11) = x) (hxV : x.natAbs ≤ V)
    (hVo : b + V ≤ Vo)
    (hQ : ∀ k σ', k ≤ 4 → Rep R b V σ0 c s σ' → σ' (R+8) = ((b + x.toNat : ℕ) : ℤ) →
      (∀ y, y ≠ R+8 → y ≠ R+11 → σ' y = σ y) → Q k σ') :
    Runs Vo (addr R) σ Q := by
  have fin : ∀ (τ : Regs) (k : ℕ), k ≤ 3 → Rep R b V σ0 c s τ → τ (R+11) = (x.toNat : ℤ) →
      (∀ y, y ≠ R+8 → y ≠ R+11 → τ y = σ y) →
      Runs Vo (.add (R+8) R (R+11)) τ (fun k' σ' => Q (k + k') σ') := by
    intro τ k hk hr h11 hfr
    refine r_addN b x.toNat hr.hB h11 (by omega) ?_
    refine hQ _ _ (by omega) (hr.scratch hb _ (Or.inr (Or.inr ⟨le_rfl, by omega⟩))) (by simp) ?_
    intro y h8 h11'
    rw [update_of_ne h8]; exact hfr y h8 h11'
  refine r_seq (r_ifle (fun h1 => ?_) (fun h1 => ?_))
  · rw [hx, h.hZ] at h1
    refine r_copy (fin _ _ (by omega)
      (h.scratch hb _ (Or.inr (Or.inr ⟨by omega, by omega⟩))) ?_ ?_)
    · rw [update_self, h.hZ, Int.toNat_of_nonpos h1]; rfl
    · intro y _ h11; rw [update_of_ne h11]
  · rw [hx, h.hZ] at h1
    refine r_skip (fin _ _ (by omega) h ?_ (fun _ _ _ => rfl))
    rw [hx, Int.toNat_of_nonneg (by omega)]

lemma r_body {c : ℕ} {s : St} {σ : Regs} {o : Op}
    (h : Run R b V σ0 c s σ) (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hP : P[s.pc]? = some o) (ho : o ≠ .halt) (hfit : o.Fits V) (hpcV : s.pc + 1 ≤ V) :
    Runs Vo (body R o) σ (Done R b V σ0 c (stepOp P s)) := by
  have hbV : b + V ≤ Vo := by omega
  have hbd := h.hbd
  have hstep : stepOp P s = stepOp [o] ⟨0, s.mem⟩ ∨ True := Or.inr trivial
  have wrbDone : ∀ (τ : Regs) (d : ℕ) (v : ℤ) (k0 : ℕ), k0 ≤ 30 → Rep R b V σ0 c s τ → d ≤ V →
      τ (R+3) = s.pc → τ (R+4) = 0 → τ (R+14) = v →
      Runs Vo (wrb R d) τ (fun k σ' => Done R b V σ0 c (s.set d v) (k0 + k) σ') := by
    intro τ d v k0 hk0 hr hd h3 h4 h14
    refine r_wrb hr hb hbV hd h3 hpcV h4 h14 ?_
    intro k σ' hk hp
    exact ⟨by omega, hp⟩
  have sc : ∀ y x : ℕ, ∀ w : ℤ, ∀ τ : Regs, y ≠ x → update τ x w y = τ y :=
    fun y x w τ hne => update_of_ne hne _ _
  cases o with
  | halt => exact absurd rfl ho
  | const d v =>
    obtain ⟨hd, hv⟩ := hfit
    rw [show stepOp P s = s.set d v by simp [stepOp, hP]]
    refine r_seq (r_const (by omega) ?_)
    refine wrbDone _ d v 1 (by omega) (h.toRep.scratch hb _ (Or.inr (Or.inr (by omega)))) hd
      ?_ ?_ (update_self _ _ _)
    · rw [sc _ _ _ _ (by omega)]; exact h.hpc
    · rw [sc _ _ _ _ (by omega)]; exact h.hst
  | copy d a =>
    obtain ⟨hd, ha⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem a) by simp [stepOp, hP]]
    refine r_seq (r_rd h.toRep hb hbV ha ?_)
    refine wrbDone _ d _ 3 (by omega) (h.toRep.rd hb (by omega) _ _ _) hd ?_ ?_
      (update_self _ _ _)
    · rw [sc _ _ _ _ (by omega), sc _ _ _ _ (by omega), sc _ _ _ _ (by omega)]; exact h.hpc
    · rw [sc _ _ _ _ (by omega), sc _ _ _ _ (by omega), sc _ _ _ _ (by omega)]; exact h.hst
  | add d a a' =>
    obtain ⟨hd, ha, ha'⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem a + s.mem a') by simp [stepOp, hP]]
    refine r_bin h hb hbV hd ha ha' hpcV (fun τ h1 h2 Q hQ => ?_)
    have e : (τ (R+11) + τ (R+12)).natAbs ≤ Vo := by
      have := hbd a; have := hbd a'; rw [h1, h2]; omega
    refine r_add e ?_
    rw [h1, h2]; exact hQ
  | sub d a a' =>
    obtain ⟨hd, ha, ha'⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem a - s.mem a') by simp [stepOp, hP]]
    refine r_bin h hb hbV hd ha ha' hpcV (fun τ h1 h2 Q hQ => ?_)
    have e : (τ (R+11) - τ (R+12)).natAbs ≤ Vo := by
      have := hbd a; have := hbd a'; rw [h1, h2]; omega
    refine r_sub e ?_
    rw [h1, h2]; exact hQ
  | mul d a a' =>
    obtain ⟨hd, ha, ha'⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem a * s.mem a') by simp [stepOp, hP]]
    refine r_bin h hb hbV hd ha ha' hpcV (fun τ h1 h2 Q hQ => ?_)
    have e : (τ (R+11) * τ (R+12)).natAbs ≤ Vo := by
      rw [h1, h2, Int.natAbs_mul]
      exact le_trans (Nat.mul_le_mul (hbd a) (hbd a')) (by omega)
    refine r_mul e ?_
    rw [h1, h2]; exact hQ
  | div d a a' =>
    obtain ⟨hd, ha, ha'⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem a / s.mem a') by simp [stepOp, hP]]
    refine r_bin h hb hbV hd ha ha' hpcV (fun τ h1 h2 Q hQ => ?_)
    have e : (τ (R+11) / τ (R+12)).natAbs ≤ Vo := by
      rw [h1, h2]
      exact le_trans (Int.natAbs_ediv_le_natAbs _ _) (le_trans (hbd a) (by omega))
    refine r_div e ?_
    rw [h1, h2]; exact hQ
  | mod d a a' =>
    obtain ⟨hd, ha, ha'⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem a % s.mem a') by simp [stepOp, hP]]
    refine r_bin h hb hbV hd ha ha' hpcV (fun τ h1 h2 Q hQ => ?_)
    have e : (τ (R+11) % τ (R+12)).natAbs ≤ Vo := by
      rw [h1, h2]
      have hx := hbd a
      have hy := hbd a'
      by_cases hz : s.mem a' = 0
      · rw [hz, Int.emod_zero]; omega
      · have h1 := Int.emod_nonneg (s.mem a) hz
        have h2 := Int.emod_lt (s.mem a) hz
        omega
    refine r_mod e ?_
    rw [h1, h2]; exact hQ
  | jle a a' t =>
    obtain ⟨ha, ha', ht⟩ := hfit
    rw [show stepOp P s = ⟨if s.mem a ≤ s.mem a' then t else s.pc + 1, s.mem⟩ by
      simp [stepOp, hP]]
    refine r_seq (r_rd h.toRep hb hbV ha ?_)
    have h1 := h.toRep.rd hb (x := R+11) (by omega) (a:ℤ) ((b+a : ℕ):ℤ) (s.mem a)
    refine r_seq (r_rd h1 hb hbV ha' ?_)
    have h2 := h1.rd hb (x := R+12) (by omega) (a':ℤ) ((b+a' : ℕ):ℤ) (s.mem a')
    set τ := update (update (update (update (update (update σ (R+8) (a:ℤ)) (R+8) ((b+a : ℕ):ℤ))
      (R+11) (s.mem a)) (R+8) (a':ℤ)) (R+8) ((b+a' : ℕ):ℤ)) (R+12) (s.mem a') with hτ
    have t11 : τ (R+11) = s.mem a := by
      rw [hτ, sc _ _ _ _ (by omega), sc _ _ _ _ (by omega), sc _ _ _ _ (by omega),
        update_self]
    have t12 : τ (R+12) = s.mem a' := by rw [hτ, update_self]
    have t3 : τ (R+3) = s.pc := by
      simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
      exact h.hpc
    have t4 : τ (R+4) = 0 := by
      simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
      exact h.hst
    refine r_ifle (fun hc => ?_) (fun hc => ?_)
    · rw [t11, t12] at hc
      refine r_const (by simpa using (by omega : t ≤ Vo)) ⟨by omega, Or.inl ⟨?_, hbd⟩⟩
      rw [if_pos hc]
      have := h2.scratch hb (x := R+3) (t:ℤ) (Or.inl rfl)
      refine ⟨⟨this.hB, this.hZ, this.hO, this.hV, this.hNV, this.hC, this.hmem, this.hbd,
        this.hframe⟩, update_self _ _ _, ?_⟩
      rw [sc _ _ _ _ (by omega)]; exact t4
    · rw [t11, t12] at hc
      have h2' : Rep R b V σ0 c ⟨s.pc+1, s.mem⟩ τ :=
        ⟨h2.hB, h2.hZ, h2.hO, h2.hV, h2.hNV, h2.hC, h2.hmem, h2.hbd, h2.hframe⟩
      refine r_next (s := s) h2' hb t3 t4 rfl (by omega) (fun σ' hr => ?_)
      refine ⟨by omega, Or.inl ⟨?_, hbd⟩⟩
      rw [if_neg hc]; exact hr
  | load d a =>
    obtain ⟨hd, ha⟩ := hfit
    rw [show stepOp P s = s.set d (s.mem (s.mem a).toNat) by simp [stepOp, hP]]
    refine r_seq (r_rd h.toRep hb hbV ha ?_)
    have h1 := h.toRep.rd hb (x := R+11) (by omega) (a:ℤ) ((b+a : ℕ):ℤ) (s.mem a)
    refine r_seq (r_addr h1 hb (update_self _ _ _) (hbd a) hbV (fun k τ hk hr h8 hfr => ?_))
    have hn : (s.mem a).toNat ≤ V := by have := hbd a; omega
    refine r_seq (r_loadN _ (s.mem (s.mem a).toNat) h8 (hr.hmem _ hn) ?_)
    have e : ∀ y, y ≠ R+8 → y ≠ R+11 → y ≠ R+14 → τ y = σ y := by
      intro y h8 h11 _
      rw [hfr y h8 h11, sc _ _ _ _ h11, sc _ _ _ _ h8, sc _ _ _ _ h8]
    have := wrbDone (update τ (R+14) (s.mem (s.mem a).toNat)) d (s.mem (s.mem a).toNat)
      (3 + (k + 1)) (by omega) (hr.scratch hb _ (Or.inr (Or.inr (by omega)))) hd
      (by rw [sc _ _ _ _ (by omega), e _ (by omega) (by omega) (by omega)]; exact h.hpc)
      (by rw [sc _ _ _ _ (by omega), e _ (by omega) (by omega) (by omega)]; exact h.hst)
      (update_self _ _ _)
    refine r_mono this (fun k' σ' hd => ?_)
    simpa only [Nat.add_assoc] using hd
  | store a a' =>
    obtain ⟨ha, ha'⟩ := hfit
    rw [show stepOp P s = s.set (s.mem a).toNat (s.mem a') by simp [stepOp, hP]]
    refine r_seq (r_rd h.toRep hb hbV ha ?_)
    have h1 := h.toRep.rd hb (x := R+11) (by omega) (a:ℤ) ((b+a : ℕ):ℤ) (s.mem a)
    refine r_seq (r_rd h1 hb hbV ha' ?_)
    have h2 := h1.rd hb (x := R+14) (by omega) (a':ℤ) ((b+a' : ℕ):ℤ) (s.mem a')
    set τ := update (update (update (update (update (update σ (R+8) (a:ℤ)) (R+8) ((b+a : ℕ):ℤ))
      (R+11) (s.mem a)) (R+8) (a':ℤ)) (R+8) ((b+a' : ℕ):ℤ)) (R+14) (s.mem a') with hτ
    have t11 : τ (R+11) = s.mem a := by
      rw [hτ, sc _ _ _ _ (by omega), sc _ _ _ _ (by omega), sc _ _ _ _ (by omega),
        update_self]
    have t14 : τ (R+14) = s.mem a' := by rw [hτ, update_self]
    have t3 : τ (R+3) = s.pc := by
      simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
      exact h.hpc
    have t4 : τ (R+4) = 0 := by
      simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
      exact h.hst
    refine r_seq (r_addr h2 hb t11 (hbd a) hbV (fun k τ' hk hr h8 hfr => ?_))
    have hn : (s.mem a).toNat ≤ V := by have := hbd a; omega
    refine r_seq (r_storeN _ (s.mem a') h8 (by rw [hfr _ (by omega) (by omega)]; exact t14) ?_)
    have hw := hr.write hb hn (hbd a') (s.pc+1)
    refine r_next (s := s) hw hb ?_ ?_ rfl (by omega) (fun σ' hrun => ?_)
    · rw [sc _ _ _ _ (by omega), hfr _ (by omega) (by omega)]; exact t3
    · rw [sc _ _ _ _ (by omega), hfr _ (by omega) (by omega)]; exact t4
    · exact ⟨by omega, Or.inl ⟨hrun, hw.hbd⟩⟩

/-- The outcome of one pass through the loop body. -/
def Pass (R b V : ℕ) (σ0 : Regs) (P : List Op) (c : ℕ) (s : St) (σ' : Regs) : Prop :=
  (isHalt P s ∧ σ' (R+4) = 1 ∧ Rep R b V σ0 c s σ') ∨
  (¬ isHalt P s ∧ c = 0 ∧ σ' (R+4) = 2 ∧ ∃ c', Rep R b V σ0 c' s σ') ∨
  (¬ isHalt P s ∧ ∃ c', c = c' + 1 ∧ Done R b V σ0 c' (stepOp P s) 0 σ')

lemma r_stop {c : ℕ} {s : St} {σ : Regs} (h : Run R b V σ0 c s σ) (hb : R + 16 ≤ b)
    (hVo : 2 ≤ Vo) (hh : isHalt P s) :
    Runs Vo (.const (R+4) 1) σ (fun k σ' => k ≤ 1 ∧ Pass R b V σ0 P c s σ') := by
  refine r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ⟨le_rfl, Or.inl ⟨hh, by simp, ?_⟩⟩
  exact h.toRep.scratch hb _ (Or.inr (Or.inl rfl))

lemma r_clocked {c : ℕ} {s : St} {σ : Regs} {o : Op}
    (h : Run R b V σ0 c s σ) (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hP : P[s.pc]? = some o) (hfit : o.Fits V) (hpcV : s.pc + 1 ≤ V) (hc : c ≤ Vo) :
    Runs Vo (clocked R o) σ (fun k σ' => k ≤ 44 ∧ Pass R b V σ0 P c s σ') := by
  by_cases ho : o = .halt
  · subst ho
    exact r_mono (r_stop h hb (by omega) (Or.inr hP)) (fun k σ' hk => ⟨by omega, hk.2⟩)
  have hnh : ¬ isHalt P s := by
    rintro (h1 | h1)
    · rw [hP] at h1; exact Option.some_ne_none _ h1
    · rw [hP] at h1; exact ho (Option.some.inj h1)
  have e : clocked R o =
      .ifle (R+5) (R+1) (fail R) (.seq (.sub (R+5) (R+5) (R+2)) (body R o)) := by
    cases o <;> first | rfl | exact absurd rfl ho
  rw [e]
  refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
  · rw [h.hC, h.hZ] at h1
    have c0 : c = 0 := by omega
    refine r_const (show (2:ℤ).natAbs ≤ Vo by simp; omega)
      ⟨by omega, Or.inr (Or.inl ⟨hnh, c0, by simp, c, ?_⟩)⟩
    exact h.toRep.scratch hb _ (Or.inr (Or.inl rfl))
  · rw [h.hC, h.hZ] at h1
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    refine r_seq (r_subN (c'+1) 1 h.hC h.hO (by omega) hc ?_)
    rw [show c' + 1 - 1 = c' by omega]
    have hr : Run R b V σ0 c' s (update σ (R+5) (c':ℤ)) := by
      have ne : ∀ y, y ≠ R+5 → update σ (R+5) (c':ℤ) y = σ y := fun y hy => update_of_ne hy _ _
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hbd, ?_⟩, ?_, ?_⟩
      · rw [ne _ (by omega)]; exact h.hB
      · rw [ne _ (by omega)]; exact h.hZ
      · rw [ne _ (by omega)]; exact h.hO
      · rw [ne _ (by omega)]; exact h.hV
      · rw [ne _ (by omega)]; exact h.hNV
      · simp
      · intro j hj; rw [ne _ (by omega)]; exact h.hmem j hj
      · intro y hy; rw [ne _ (by omega)]; exact h.hframe y hy
      · rw [ne _ (by omega)]; exact h.hpc
      · rw [ne _ (by omega)]; exact h.hst
    refine r_mono (r_body hr hb hVo hP ho hfit hpcV) (fun k σ' hd => ?_)
    refine ⟨by have := hd.1; omega, Or.inr (Or.inr ⟨hnh, c', rfl, by omega, hd.2⟩)⟩

lemma r_dispatch (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hlen : P.length ≤ V) (hfit : ∀ o ∈ P, o.Fits V) {c : ℕ} (hc : c ≤ Vo) {s : St} :
    ∀ (ops : List Op) (i : ℕ), P.drop i = ops → i ≤ P.length → i ≤ s.pc → ∀ σ,
      Run R b V σ0 c s σ →
      Runs Vo (dispatch R ops i) σ
        (fun k σ' => k ≤ 4 * ops.length + 45 ∧ Pass R b V σ0 P c s σ') := by
  intro ops
  induction ops with
  | nil =>
    intro i hd hi hipc σ h
    have : P.length ≤ i := List.drop_eq_nil_iff.mp hd
    have hh : isHalt P s := Or.inl (List.getElem?_eq_none (by omega))
    exact r_mono (r_stop h hb (by omega) hh) (fun k σ' hk => ⟨by omega, hk.2⟩)
  | cons o os ih =>
    intro i hd hi hipc σ h
    have hil : i < P.length := by
      by_contra hn
      rw [List.drop_eq_nil_iff.mpr (by omega)] at hd
      simp at hd
    rw [List.drop_eq_getElem_cons hil] at hd
    obtain ⟨ho, hos⟩ := List.cons.inj hd
    refine r_seq (r_constN i (by omega) ?_)
    have h' : Run R b V σ0 c s (update σ (R+13) (i:ℤ)) := by
      refine ⟨h.toRep.scratch hb _ (Or.inr (Or.inr (by omega))), ?_, ?_⟩
      · rw [update_of_ne (by omega)]; exact h.hpc
      · rw [update_of_ne (by omega)]; exact h.hst
    refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
    · rw [h'.hpc, update_self] at h1
      have hpc : s.pc = i := by omega
      have hPpc : P[s.pc]? = some o := by rw [hpc, List.getElem?_eq_getElem hil, ho]
      refine r_mono (r_clocked h' hb hVo hPpc (hfit o (List.mem_of_getElem? hPpc))
        (by omega) hc) (fun k σ' hk => ?_)
      exact ⟨by simp only [List.length_cons]; omega, hk.2⟩
    · rw [h'.hpc, update_self] at h1
      refine r_mono (ih (i+1) hos (by omega) (by omega) _ h') (fun k σ' hk => ?_)
      exact ⟨by simp only [List.length_cons]; omega, hk.2⟩

/-- The final registers of a simulation of at most `c` instructions, run in `k` steps. -/
def Outcome (R b V : ℕ) (σ0 : Regs) (P : List Op) (c : ℕ) (s : St) (k : ℕ) (σ' : Regs) : Prop :=
  Frame R b V σ0 σ' ∧
  ((σ' (R+4) = 1 ∧ ∃ t ≤ c, Halts P V s t ∧ (∀ u < t, ¬ isHalt P ((stepOp P)^[u] s)) ∧
      k ≤ (4 * P.length + 48) * (t+1) ∧
      ∀ j ≤ V, σ' (b+j) = ((stepOp P)^[t] s).mem j) ∨
   (σ' (R+4) = 2 ∧ (¬ ∃ t ≤ c, Halts P V s t) ∧ k ≤ (4 * P.length + 48) * (c+1)))

lemma r_loop (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hlen : P.length ≤ V) (hfit : ∀ o ∈ P, o.Fits V) :
    ∀ (c : ℕ), c ≤ Vo → ∀ (s : St) (σ : Regs), Run R b V σ0 c s σ →
      Runs Vo (.whilelt (R+4) (R+2) (dispatch R P 0)) σ (Outcome R b V σ0 P c s) := by
  -- leaving the loop
  have done : ∀ σ : Regs, σ (R+2) = 1 → (σ (R+4) = 1 ∨ σ (R+4) = 2) →
      Exec Vo (.whilelt (R+4) (R+2) (dispatch R P 0)) σ 1 σ := by
    intro σ h2 h4
    refine .while_done _ _ _ _ ?_
    rcases h4 with h4 | h4 <;> rw [h4, h2] <;> omega
  intro c
  induction c with
  | zero =>
    intro hc s σ h
    obtain ⟨k1, σ1, he1, hk1, hp⟩ := r_dispatch (Vo := Vo) hb hVo hlen hfit hc P 0 rfl
      (Nat.zero_le _) (Nat.zero_le _) σ h
    have hlt : σ (R+4) < σ (R+2) := by rw [h.hst, h.hO]; omega
    rcases hp with ⟨hh, hst, hr⟩ | ⟨hh, _, hst, c', hr⟩ | ⟨_, c', hc', _⟩
    · refine ⟨_, σ1, .while_step _ _ _ _ _ _ _ _ hlt he1 (done σ1 hr.hO (Or.inl hst)),
        hr.hframe, Or.inl ⟨hst, 0, le_rfl, ⟨hh, ?_⟩, fun u hu => absurd hu (Nat.not_lt_zero u),
          by omega, hr.hmem⟩⟩
      intro u hu
      obtain rfl : u = 0 := by omega
      exact h.hbd
    · refine ⟨_, σ1, .while_step _ _ _ _ _ _ _ _ hlt he1 (done σ1 hr.hO (Or.inr hst)),
        hr.hframe, Or.inr ⟨hst, ?_, by omega⟩⟩
      rintro ⟨t, ht, hhalt, _⟩
      obtain rfl : t = 0 := by omega
      exact hh hhalt
    · omega
  | succ c ih =>
    intro hc s σ h
    obtain ⟨k1, σ1, he1, hk1, hp⟩ := r_dispatch (Vo := Vo) hb hVo hlen hfit hc P 0 rfl
      (Nat.zero_le _) (Nat.zero_le _) σ h
    have hlt : σ (R+4) < σ (R+2) := by rw [h.hst, h.hO]; omega
    rcases hp with ⟨hh, hst, hr⟩ | ⟨_, h0, _⟩ | ⟨hnh, c', hc', _, hd⟩
    · refine ⟨_, σ1, .while_step _ _ _ _ _ _ _ _ hlt he1 (done σ1 hr.hO (Or.inl hst)),
        hr.hframe, Or.inl ⟨hst, 0, Nat.zero_le _, ⟨hh, ?_⟩,
          fun u hu => absurd hu (Nat.not_lt_zero u), by omega, hr.hmem⟩⟩
      intro u hu
      obtain rfl : u = 0 := by omega
      exact h.hbd
    · omega
    obtain rfl : c' = c := by omega
    rcases hd with ⟨hrun, hbd⟩ | ⟨hst, h2, hnb, hfr⟩
    · obtain ⟨k2, σ2, he2, hfr, hout⟩ := ih (by omega) _ σ1 hrun
      refine ⟨_, σ2, .while_step _ _ _ _ _ _ _ _ hlt he1 he2, hfr, ?_⟩
      have shift : ∀ t, Halts P V s (t+1) ↔ Halts P V (stepOp P s) t := by
        intro t
        unfold Halts
        rw [Function.iterate_succ_apply]
        refine and_congr_right' ⟨fun H u hu => ?_, fun H u hu => ?_⟩
        · rw [← Function.iterate_succ_apply]; exact H (u+1) (by omega)
        · rcases u with _ | u
          · exact h.hbd
          · rw [Function.iterate_succ_apply]; exact H u (by omega)
      rcases hout with ⟨hst, t, ht, hhalt, hmin, hk, hm⟩ | ⟨hst, hno, hk⟩
      · refine Or.inl ⟨hst, t+1, by omega, (shift t).mpr hhalt, ?_, ?_, ?_⟩
        · intro u hu
          rcases u with _ | u
          · exact hnh
          · rw [Function.iterate_succ_apply]; exact hmin u (by omega)
        · have : (4 * P.length + 48) * (t+1+1) =
              (4 * P.length + 48) * (t+1) + (4 * P.length + 48) := by ring
          omega
        · intro j hj
          rw [Function.iterate_succ_apply]; exact hm j hj
      · refine Or.inr ⟨hst, ?_, ?_⟩
        · rintro ⟨t, ht, H⟩
          rcases t with _ | t
          · exact hnh H.1
          · exact hno ⟨t, by omega, (shift t).mp H⟩
        · have : (4 * P.length + 48) * (c'+1+1) =
              (4 * P.length + 48) * (c'+1) + (4 * P.length + 48) := by ring
          omega
    · refine ⟨_, σ1, .while_step _ _ _ _ _ _ _ _ hlt he1 (done σ1 h2 (Or.inr hst)),
        hfr, Or.inr ⟨hst, ?_, ?_⟩⟩
      · rintro ⟨t, ht, H⟩
        rcases t with _ | t
        · exact hnh H.1
        · exact hnb (H.2 1 (by omega))
      · have : (4 * P.length + 48) * (c'+1+1) =
            (4 * P.length + 48) * (c'+1) + (4 * P.length + 48) := by ring
        have : 4 * P.length + 48 ≤ (4 * P.length + 48) * (c'+1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega

/-- **The subroutine call.** Let the registers hold the base `b` in `R`, the bound `V` in `R+6`,
the instruction budget `T` in `R+5`, and the initial memory `mem` of the emulated program in
`b, …, b+V`. Then `sim R P` terminates; either the status `R+4` is `1`, the emulated program halted
after some `t ≤ T` instructions with every value bounded by `V`, the block holds its memory, and the
cost is `O(t+1)`; or the status is `2`, there is no such run within `T` instructions, and the cost is
`O(T+1)`. Registers outside `R+1, …, R+15` and the block are unchanged. -/
theorem _root_.MinDegST.Chains.chk_sim_spec (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hlen : P.length ≤ V) (hfit : ∀ o ∈ P, o.Fits V) {T : ℕ} (hT : T ≤ Vo)
    (mem : ℕ → ℤ) (hmem : ∀ j, (mem j).natAbs ≤ V) (σ : Regs) (hB : σ R = b)
    (hV : σ (R+6) = V) (hC : σ (R+5) = T) (hm : ∀ j ≤ V, σ (b+j) = mem j) :
    Runs Vo (sim R P) σ (fun k σ' =>
      Frame R b V σ σ' ∧
      ((σ' (R+4) = 1 ∧ ∃ t ≤ T, Halts P V ⟨0, mem⟩ t ∧
          (∀ u < t, ¬ isHalt P ((stepOp P)^[u] ⟨0, mem⟩)) ∧ k ≤ (4 * P.length + 48) * (t+1) + 5 ∧
          ∀ j ≤ V, σ' (b+j) = ((stepOp P)^[t] ⟨0, mem⟩).mem j) ∨
       (σ' (R+4) = 2 ∧ (¬ ∃ t ≤ T, Halts P V ⟨0, mem⟩ t) ∧
          k ≤ (4 * P.length + 48) * (T+1) + 5))) := by
  refine r_seq ?_
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ?_)
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  set τ := update (update (update (update σ (R+1) 0) (R+2) 1) (R+3) 0) (R+4) 0 with hτ
  have e : ∀ x, x ≠ R+1 → x ≠ R+2 → x ≠ R+3 → x ≠ R+4 → τ x = σ x := by
    intro x h1 h2 h3 h4
    rw [hτ, update_of_ne h4, update_of_ne h3, update_of_ne h2, update_of_ne h1]
  have t1 : τ (R+1) = 0 := by
    simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
  have t2 : τ (R+2) = 1 := by
    simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
  have t3 : τ (R+3) = 0 := by
    simp only [hτ, update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
  have t4 : τ (R+4) = 0 := by rw [hτ, update_self]
  have t6 : τ (R+6) = V := by
    rw [e _ (by omega) (by omega) (by omega) (by omega)]; exact hV
  have esub : τ (R+1) - τ (R+6) = -(V:ℤ) := by rw [t1, t6]; omega
  refine r_sub (by rw [esub]; simp; omega) ?_
  rw [esub]
  set υ := update τ (R+7) (-(V:ℤ)) with hυ
  have f : ∀ x, x ≠ R+1 → x ≠ R+2 → x ≠ R+3 → x ≠ R+4 → x ≠ R+7 → υ x = σ x := by
    intro x h1 h2 h3 h4 h7
    rw [hυ, update_of_ne h7]; exact e x h1 h2 h3 h4
  have g : ∀ x, x ≠ R+7 → υ x = τ x := fun x hx => by rw [hυ, update_of_ne hx]
  have hrun : Run R b V σ T ⟨0, mem⟩ υ := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem, ?_⟩, ?_, ?_⟩
    · rw [f _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hB
    · rw [g _ (by omega)]; exact t1
    · rw [g _ (by omega)]; exact t2
    · rw [g _ (by omega)]; exact t6
    · rw [hυ, update_self]
    · rw [f _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hC
    · intro j hj
      rw [f _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm j hj
    · intro x hx
      exact f x (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [g _ (by omega)]; exact t3
    · rw [g _ (by omega)]; exact t4
  refine r_mono (r_loop hb hVo hlen hfit T hT _ _ hrun) (fun k σ' h => ?_)
  obtain ⟨hfr, h | h⟩ := h
  · obtain ⟨hst, t, ht, hh, hmin, hk, hm'⟩ := h
    exact ⟨hfr, Or.inl ⟨hst, t, ht, hh, hmin, by omega, hm'⟩⟩
  · obtain ⟨hst, hno, hk⟩ := h
    exact ⟨hfr, Or.inr ⟨hst, hno, by omega⟩⟩

end
end MinDegST.Sim
end

theorem solution : type_of% @MinDegST.Chains.chk_sim_spec := @MinDegST.Chains.chk_sim_spec
