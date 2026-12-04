-- Prove2me | solution 1 for MinDegST.Chains.chains_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:01:58.733382+00:00
-- url     : https://prove2.me/submissions/79d68d95-a7b7-4cc1-9f88-6405d26fb834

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
import Theorems.hex_f5.hex_4e.Thm_MinDegST_Chains_build_spec
import Theorems.hex_e5.hex_d1.Thm_MinDegST_Chains_regions_spec
import Theorems.hex_38.hex_45.Thm_MinDegST_Chains_mols_spec
import Theorems.hex_b9.hex_64.Thm_MinDegST_Chains_parBfs_spec
import Theorems.hex_e0.hex_40.Thm_MinDegST_Chains_scan_spec
import Theorems.hex_7c.hex_a7.Thm_MinDegST_Chains_mainBfs_spec
import Theorems.hex_f8.hex_48.Thm_MinDegST_Chains_emit_spec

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

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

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

theorem nbr_length_le (es : List (ℕ × ℕ)) (v : ℕ) : (nbr es v).length ≤ 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [nbr, nbrFrom]
  | append_singleton es e ih =>
    rw [nbr_snoc_length, List.length_append, List.length_singleton]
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

theorem Seg.frame {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ x, a ≤ x → x < a + l.length → σ' x = σ x) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem famEnc_split (rg : List (List ℕ)) (j : ℕ) (hj : j < rg.length) :
    famEnc rg = (rg.length :: (rg.take j).flatMap fun S => S.length :: S) ++
      (rg[j]).length :: (rg[j] ++ (rg.drop (j + 1)).flatMap fun S => S.length :: S) := by
  unfold famEnc
  rw [List.cons_append]
  congr 1
  conv_lhs => rw [← List.take_append_drop j rg, List.drop_eq_getElem_cons hj]
  rw [List.flatMap_append, List.flatMap_cons, List.cons_append]

theorem off_succ (rg : List (List ℕ)) (j : ℕ) (hj : j < rg.length) :
    off rg (j + 1) = off rg j + 1 + (rg[j]).length := by
  unfold off
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append]
  simp [add_assoc, add_comm]
  omega

theorem off_le (rg : List (List ℕ)) (j : ℕ) : off rg j ≤ (famEnc rg).length := by
  unfold off famEnc
  have h : rg.flatMap (fun S => S.length :: S) =
      (rg.take j).flatMap (fun S => S.length :: S) ++ (rg.drop j).flatMap (fun S => S.length :: S) := by
    rw [← List.flatMap_append, List.take_append_drop]
  conv_rhs => rw [h]
  simp only [List.length_cons, List.length_append]
  omega

theorem fam_len_cell {σ : Regs} {fa : ℕ} {rg : List (List ℕ)} (h : Seg σ fa (famEnc rg)) (j : ℕ)
    (hj : j < rg.length) : Seg σ (fa + off rg j) ((rg[j]).length :: rg[j]) := by
  intro i hi
  have e := famEnc_split rg j hj
  have hlen : off rg j + i < (famEnc rg).length := by
    have h1 := off_le rg (j + 1)
    rw [off_succ rg j hj] at h1
    simp only [List.length_cons] at hi
    omega
  rw [Nat.add_assoc, h _ hlen]
  have : (famEnc rg)[off rg j + i]? = ((rg[j]).length :: rg[j])[i]? := by
    rw [e, List.getElem?_append_right (by simp [off, add_comm])]
    have : off rg j + i - (rg.length :: (rg.take j).flatMap fun S => S.length :: S).length = i := by
      simp [off, add_comm]
    rw [this, ← List.cons_append, List.getElem?_append_left hi]
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi] at this
  rw [Option.some.inj this]

theorem triples_length (ms : List (ℕ × ℕ × ℕ)) : (triples ms).length = 3 * ms.length := by
  induction ms with
  | nil => rfl
  | cons e t ih =>
    simp only [triples, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem Regs0.frame {n k m H : ℕ} {σ σ' : Regs} (h : Regs0 n k m H σ) (e : ∀ a < 34, σ' a = σ a) :
    Regs0 n k m H σ' := by
  obtain ⟨a, b, c, d, f, g, i, j, k', l, m', n', o, p, q, r, s, t, u, v, w⟩ := h
  constructor <;> (rw [e _ (by omega)]; assumption)

theorem Lists.mono' {σ : Regs} {h n lo free free' : ℕ} {g : ℕ → List ℕ}
    (hl : Lists σ h n lo free g) (hf : free ≤ free') : Lists σ h n lo free' g := fun v hv => by
  obtain ⟨p, hp, hll⟩ := hl v hv
  exact ⟨p, hp, hll.mono hf (fun _ _ _ => rfl)⟩

theorem famEnc_length (rg : List (List ℕ)) :
    (famEnc rg).length = 1 + rg.length + (rg.map List.length).sum := by
  have : ∀ l : List (List ℕ), (l.flatMap fun S => S.length :: S).length =
      l.length + (l.map List.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  simp [famEnc, this]; omega

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

open MinDegST.Chains

theorem _root_.MinDegST.Chains.chk_chains_spec {D : Data} {H V O aE aF aM aR : ℕ} {σ : Regs} (w : CWf D)
    (h : CIn D H V O aE aF aM aR σ) (h100 : 100 ≤ H) :
    Runs V chains σ (fun t σ' => t ≤ 3000 * (D.n + D.es.length) + 1000 ∧
      (∃ reg pc ent po T ord, COut D reg pc ent po T ord ∧
        Seg σ' O (chainsOut D reg ent T ord) ∧
        σ' 61 = ((O + (chainsOut D reg ent T ord).length : ℕ) : ℤ) ∧
        (chainsOut D reg ent T ord).length ≤ 36 * D.n + 1) ∧
      (∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H)) → σ' a = σ a)) := by
  have n1 := w.n1
  have fsn := w.fsn
  have mslen := w.mslen
  have qn := w.rgq
  have rgs := w.rgs
  have flen := famEnc_length D.rg
  have hV := h.hV
  have hO := h.hO
  have bE := h.bE
  have bF := h.bF
  have bM := h.bM
  have bR := h.bR
  have c := h.c
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = H + 18 * D.n := ⟨_, rfl⟩
  have zArr : ∀ a len, H ≤ a → a + len ≤ H + 18 * D.n → Arr σ a len (fun _ => 0) := by
    intro a len a1 a2 i hi
    rw [h.zero _ (by omega) (by omega)]; rfl
  have zLists : ∀ a, H ≤ a → a + D.n ≤ H + 18 * D.n → Lists σ a D.n lo lo (fun _ => []) := by
    intro a a1 a2 v hv
    refine ⟨0, ?_, rfl⟩
    rw [h.zero _ (by omega) (by omega)]; rfl
  unfold chains
  -- adjacency lists of the graph
  refine r_seq (r_mono (build_spec (V := V) (hr := 26) (dr := 33) (pr := 17) (cr := 16)
    (n := D.n) (hd := H + 6 * D.n) (dg := H + 15 * D.n) (P := aE) (lo := lo) (free := lo)
    (es := D.es) (g := fun _ => []) (f := fun _ => 0) (by omega) c.r10 c.r26 c.r33 h.r17 c.r16
    (hlo ▸ h.r34) h.es w.es (zLists _ (by omega) (by omega)) (zArr _ _ (by omega) (by omega))
    bE.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    le_rfl (fun _ _ => Nat.zero_le _) (by omega)) ?_)
  rintro t1 σ1 ⟨ht1, l1, -, f1, fr1⟩
  have k1 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H + 6 * D.n) ∨
      (H + 7 * D.n ≤ a ∧ a < H + 15 * D.n)) → σ1 a = σ a := fun a ha =>
    fr1 a (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f2, hf2⟩ : ∃ f2, f2 = lo + 4 * D.es.length := ⟨_, rfl⟩
  rw [← hf2] at l1 f1
  -- adjacency lists of the forest
  refine r_seq (r_mono (build_spec (V := V) (hr := 27) (dr := 20) (pr := 18) (cr := 19)
    (n := D.n) (hd := H + 7 * D.n) (dg := H) (P := aF) (lo := lo) (free := f2)
    (es := D.fs) (g := fun _ => []) (f := fun _ => 0) (σ := σ1) (by omega)
    (by rw [k1 10 (by omega)]; exact c.r10) (by rw [k1 27 (by omega)]; exact c.r27)
    (by rw [k1 20 (by omega)]; exact c.r20) (by rw [k1 18 (by omega)]; exact h.r18)
    (by rw [k1 19 (by omega)]; exact h.r19) f1
    (h.fs.frame (fun a a1 a2 => k1 a (by rw [pairs_length] at a2; omega))) w.fs
    (fun v hv => ⟨0, by
      rw [k1 _ (by omega), h.zero _ (by omega) (by omega)]; rfl, rfl⟩)
    (fun v hv => by
      rw [k1 _ (by omega), h.zero _ (by omega) (by omega)]; rfl)
    bF.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun _ _ => Nat.zero_le _) (by omega)) ?_)
  rintro t2 σ2 ⟨ht2, l2, d2, f2', fr2⟩
  have k2 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H) ∨
      (H + D.n ≤ a ∧ a < H + 6 * D.n) ∨ (H + 8 * D.n ≤ a ∧ a < H + 15 * D.n)) → σ2 a = σ a := by
    intro a ha
    rw [fr2 a (by omega) (by omega) (by omega) (by omega) (by omega), k1 a (by omega)]
  have lG2 : Lists σ2 (H + 6 * D.n) D.n lo f2 (nbr D.es) :=
    l1.frame (fun x x1 x2 => fr2 x (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun x x1 x2 => fr2 x (by omega) (by omega) (by omega) (by omega) x2)
  obtain ⟨f3, hf3⟩ : ∃ f3, f3 = f2 + 4 * D.fs.length := ⟨_, rfl⟩
  rw [← hf3] at l2 f2'
  have rg2 : Seg σ2 aR (famEnc D.rg) :=
    h.rg.frame (fun a a1 a2 => k2 a (by omega))
  -- regions
  refine r_seq (r_mono (regions_spec (V := V) (n := D.n) (H := H) (fa := aR) (σ := σ2)
    (rg := D.rg) (by rw [k2 10 (by omega)]; exact c.r10) (by rw [k2 21 (by omega)]; exact c.r21)
    (by rw [k2 25 (by omega)]; exact c.r25) (by rw [k2 36 (by omega)]; exact h.r36) rg2 w.rgl
    w.rgd qn
    (fun i hi => by rw [k2 _ (by omega), h.zero _ (by omega) (by omega)]; rfl)
    h100 bR.2 bR.1 (by omega)) ?_)
  rintro t3 σ3 ⟨ht3, ⟨reg, code, areg⟩, rst, -, fr3⟩
  have k3 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H) ∨
      (H + 2 * D.n ≤ a ∧ a < H + 5 * D.n) ∨ (H + 8 * D.n ≤ a ∧ a < H + 15 * D.n)) →
      σ3 a = σ a := by
    intro a ha
    rw [fr3 a (by omega) (by omega) (by omega), k2 a (by omega)]
  have regle : ∀ v, reg v ≤ D.n := by
    intro v
    by_cases h0 : reg v = 0
    · omega
    obtain ⟨j, hj, e, -⟩ := code.to_mem v h0
    omega
  have ms3 : Seg σ3 aM (D.ms.length :: triples D.ms) :=
    h.ms.frame (fun a a1 a2 => k3 a (by
      rw [List.length_cons, triples_length] at a2; omega))
  -- molecules
  refine r_seq (r_mono (mols_spec (V := V) (n := D.n) (H := H) (ma := aM) (σ := σ3) (ms := D.ms)
    (reg := reg) (by rw [k3 10 (by omega)]; exact c.r10) (by rw [k3 11 (by omega)]; exact c.r11)
    (by rw [k3 12 (by omega)]; exact c.r12) (by rw [k3 21 (by omega)]; exact c.r21)
    (by rw [k3 22 (by omega)]; exact c.r22) (by rw [k3 23 (by omega)]; exact c.r23)
    (by rw [k3 24 (by omega)]; exact c.r24) (by rw [k3 35 (by omega)]; exact h.r35) ms3
    w.ms w.msnd mslen areg regle
    (fun i hi => by rw [k3 _ (by omega), h.zero _ (by omega) (by omega)]; rfl)
    (fun i hi => by rw [k3 _ (by omega), h.zero _ (by omega) (by omega)]; rfl)
    h100 bM.2 bM.1 (by omega)) ?_)
  rintro t4 σ4 ⟨ht4, pc0, ent, mi⟩
  have k4 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H) ∨
      (H + 8 * D.n ≤ a ∧ a < H + 15 * D.n)) → σ4 a = σ a := by
    intro a ha
    rw [mi.frame a (by omega) (by omega), k3 a (by omega)]
  have keep4 : ∀ a, (H ≤ a ∧ a < H + 2 * D.n) ∨ (H + 5 * D.n ≤ a ∧ a < f3) → σ4 a = σ3 a :=
    fun a ha => mi.frame a (by omega) (by omega)
  -- initial state of the forest search
  have pc1 : ∀ m ∈ D.ms, pc0 m.2.1 = srcCode m := fun m hm => mi.pc1 m (by simpa using hm)
  have pcz : ∀ v, (∀ m ∈ D.ms, m.2.1 ≠ v) → pc0 v = 0 := fun v hv =>
    mi.pc0 v (fun m hm => hv m (List.mem_of_mem_take hm))
  have src0 : ∀ m : ℕ × ℕ × ℕ, srcCode m ≠ 0 := by
    intro m; unfold srcCode; split <;> omega
  have pq : PQ D.n H D.fs D.ms pc0 (D.ms.map fun m => m.2.1) σ4 := by
    refine ⟨w.msnd, ?_, ?_, ?_, ?_, ?_, mi.par, ?_, ?_⟩
    · intro v hv
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
      exact (w.ms m hm).1
    · intro v _
      constructor
      · intro hv
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
        rw [pc1 m hm]; exact src0 m
      · intro hv
        by_contra c'
        exact hv (pcz v (fun m hm e => c' (List.mem_map.2 ⟨m, hm, e⟩)))
    · intro v
      by_cases e : ∃ m ∈ D.ms, m.2.1 = v
      · obtain ⟨m, hm, rfl⟩ := e
        rw [pc1 m hm]
        have := (w.ms m hm).2
        unfold srcCode; split <;> omega
      · rw [pcz v (fun m hm e' => e ⟨m, hm, e'⟩)]; omega
    · exact fun m hm => ⟨List.mem_map.2 ⟨m, hm, rfl⟩, pc1 m hm⟩
    · intro i hi hno
      have : (D.ms.map fun m => m.2.1)[i] ∈ D.ms.map fun m => m.2.1 := List.getElem_mem hi
      obtain ⟨m, hm, e⟩ := List.mem_map.1 this
      exact absurd e (hno m hm)
    · intro i hi
      rw [List.length_map] at hi
      rw [mi.q i hi hi, List.getElem_map]
    · rw [mi.r70, List.length_map]
  have lF4 : Lists σ4 (H + 7 * D.n) D.n lo f3 (nbr D.fs) :=
    l2.frame (fun x x1 x2 => by
        rw [keep4 x (by omega), fr3 x (by omega) (by omega) (by omega)])
      (fun x x1 x2 => by
        rw [keep4 x (by omega), fr3 x (by omega) (by omega) (by omega)])
  have pin : PIn D.n H lo f3 D.fs σ4 σ4 :=
    ⟨by rw [k4 10 (by omega)]; exact c.r10, by rw [k4 11 (by omega)]; exact c.r11,
      by rw [k4 12 (by omega)]; exact c.r12, by rw [k4 22 (by omega)]; exact c.r22,
      by rw [k4 23 (by omega)]; exact c.r23, by rw [k4 27 (by omega)]; exact c.r27, lF4,
      fun _ _ _ => rfl⟩
  -- forest search
  refine r_seq (r_mono (parBfs_spec (V := V) pin pq w.fs h100 (by omega) (by omega) (by omega)) ?_)
  rintro t5 σ5 ⟨ht5, ⟨pc1', po, cert1, ple, apar⟩, fr5⟩
  have k5 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H) ∨
      (H + 8 * D.n ≤ a ∧ a < H + 15 * D.n)) → σ5 a = σ a := by
    intro a ha
    rw [fr5 a (by omega) (by omega), k4 a ha]
  -- restrict the parent codes to nodes
  obtain ⟨pc, hpc⟩ : ∃ pc : ℕ → ℕ, pc = fun v => if v < D.n then pc1' v else 0 := ⟨_, rfl⟩
  have pce : ∀ v < D.n, pc v = pc1' v := fun v hv => by rw [hpc]; exact if_pos hv
  have polt := cert1.lt
  have par : ParCert D.n D.fs D.ms pc po := by
    refine ⟨cert1.nodup, cert1.lt, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [pce v hv]; exact cert1.mem v hv
    · intro m hm
      rw [pce _ (w.ms m hm).1]; exact cert1.src m hm
    · intro i hi hno
      obtain ⟨j, hj, ji, nb, ne, e⟩ := cert1.other i hi hno
      refine ⟨j, hj, ji, nb, ?_, ?_⟩
      · rw [pce _ (polt _ (List.getElem_mem hj))]; exact ne
      · rw [pce _ (polt _ (List.getElem_mem hi))]; exact e
    · intro v hv x hx ne
      rw [pce _ (polt v hv)] at ne
      rw [pce _ (nbr_lt w.fs hx)]
      exact cert1.closed v hv x hx ne
  have parlt : ∀ c' X, pc c' = X + 2 → X < D.n := by
    intro c' X e
    by_cases hc : c' < D.n
    swap
    · rw [hpc] at e; simp [hc] at e
    have mem : c' ∈ po := (par.mem c' hc).2 (by omega)
    by_cases s : ∃ m ∈ D.ms, m.2.1 = c'
    · obtain ⟨m, hm, rfl⟩ := s
      rw [(par.src m hm).2] at e
      have := (w.ms m hm).2
      unfold srcCode at e; split at e <;> omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 mem
      obtain ⟨j, hj, -, -, -, e'⟩ := par.other i hi (fun m hm e'' => s ⟨m, hm, e''⟩)
      have := polt _ (List.getElem_mem hj)
      omega
  have g : Good D reg pc := by
    refine ⟨n1, qn, w.es, w.rgl, rgs, code, parlt, ?_, ?_⟩
    · intro c'
      rw [hpc]
      dsimp only
      split
      · exact ple _
      · omega
    · exact fun v => nbr_length_le D.fs v
  have Lay : Layout D H lo f3 V := ⟨h100, by omega, by omega, by omega⟩
  have keep5 : ∀ a, (H ≤ a ∧ a < H + 2 * D.n) ∨ (H + 5 * D.n ≤ a ∧ a < f3) → σ5 a = σ3 a :=
    fun a ha => by rw [fr5 a (by omega) (by omega), keep4 a ha]
  have c5 : Regs0 D.n D.k D.es.length H σ5 :=
    c.frame (fun a ha => k5 a (Or.inl ha))
  have st : Stat D reg pc H lo f3 σ5 := by
    refine ⟨c5, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [keep5 _ (by omega), fr3 _ (by omega) (by omega) (by omega), d2 v hv]
      simp [Data.deg]
    · intro v hv
      rw [keep5 _ (by omega)]; exact areg v hv
    · intro v hv
      rw [apar v hv, pce v hv]
    · intro j hj
      have ol := off_le D.rg (j + 1)
      rw [off_succ D.rg j hj] at ol
      refine ⟨aR + off D.rg j, ?_, ?_, by omega, by omega⟩
      · rw [fr5 _ (by omega) (by omega), mi.frame _ (by omega) (by omega)]
        exact rst j hj
      · refine (fam_len_cell rg2 j hj).frame (fun x x1 x2 => ?_)
        rw [List.length_cons] at x2
        rw [k5 x (by omega), k2 x (by omega)]
    · refine Lists.mono' (free := f2) (lG2.frame (fun x x1 x2 => ?_) (fun x x1 x2 => ?_)) (by omega)
      · rw [keep5 x (by omega), fr3 x (by omega) (by omega) (by omega)]
      · rw [keep5 x (by omega), fr3 x (by omega) (by omega) (by omega)]
  have zer5 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ5 a = 0 := fun a a1 a2 => by
    rw [k5 a (by omega)]; exact h.zero a (by omega) (by omega)
  have es5 : Seg σ5 aE (pairs D.es) :=
    h.es.frame (fun a a1 a2 => k5 a (by rw [pairs_length] at a2; omega))
  -- terminal regions
  refine r_seq (r_mono (scan_spec g Lay st (aEs := aE) (by rw [k5 17 (by omega)]; exact h.r17)
    es5 bE.1 bE.2 zer5) ?_)
  rintro t6 σ6 ⟨ht6, ⟨T0, ord0, bq0, two, cl⟩, fr6⟩
  have k6 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H)) → σ6 a = σ a := by
    intro a ha
    rw [fr6 a (by omega) (by omega), k5 a (by omega)]
  have st6 : Stat D reg pc H lo f3 σ6 := by
    have e : ∀ a, (a < 50 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) → σ6 a = σ5 a := fr6
    refine ⟨st.c.frame (fun a ha => e a (by omega) (by omega)), ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [e _ (by omega) (by omega)]; exact st.deg v hv
    · intro v hv
      rw [e _ (by omega) (by omega)]; exact st.reg v hv
    · intro v hv
      rw [e _ (by omega) (by omega)]; exact st.par v hv
    · intro j hj
      obtain ⟨a, a1, a2, a3, a4⟩ := st.rs j hj
      refine ⟨a, by rw [e _ (by omega) (by omega)]; exact a1, a2.frame (fun x x1 x2 => ?_), a3, a4⟩
      rw [List.length_cons] at x2
      exact e x (by omega) (by omega)
    · exact st.lists.frame (fun x x1 x2 => e x (by omega) (by omega))
        (fun x x1 x2 => e x (by omega) (by omega))
  -- main search
  refine r_seq (r_mono (mainBfs_spec g Lay st6 bq0 two cl) ?_)
  rintro t7 σ7 ⟨ht7, ⟨T, ord, bq, cert⟩, fr7⟩
  have k7 : ∀ a, (a < 34 ∨ (35 ≤ a ∧ a < 40) ∨ (100 ≤ a ∧ a < H)) → σ7 a = σ a := by
    intro a ha
    rw [fr7 a (by omega) (by omega), k6 a ha]
  have keep7 : ∀ a, H + 4 * D.n ≤ a → a < H + 5 * D.n → σ7 a = σ4 a := by
    intro a a1 a2
    rw [fr7 a (by omega) (by omega), fr6 a (by omega) (by omega), fr5 a (by omega) (by omega)]
  have ent01 := mi.ent01
  have pre : EPre D reg ent T ord H O σ7 := by
    refine ⟨c.frame (fun a ha => k7 a (Or.inl ha)), ?_, ?_, ent01, bq.dist, bq.down,
      bq.ew, bq.ez, bq.q, by rw [k7 37 (by omega)]; exact h.r37⟩
    · intro v hv
      rw [fr7 _ (by omega) (by omega), st6.reg v hv]
    · intro j hj
      rw [keep7 _ (by omega) (by omega)]; exact mi.enta j (by omega)
  have EL : ELay D H O V := ⟨h100, h.hO, by omega, h.hV2⟩
  refine r_mono (emit_spec g EL pre cert bq.r90) ?_
  rintro t8 σ8 ⟨ht8, oc, oseg, o61, olen, ocnt, fr8⟩
  have entiff : ∀ j < D.rg.length, (ent j = 1 ↔ IsEntry D j) := by
    intro j hj
    rw [mi.ent1 j, List.take_length]
    constructor
    · rintro ⟨m, hm, m1, e⟩
      refine ⟨hj, m, hm, m1, ?_⟩
      obtain ⟨j', hj', e', mem⟩ := code.to_mem m.2.1 (by omega)
      have : j' = j := by omega
      subst this
      exact mem
    · rintro ⟨_, m, hm, m1, mem⟩
      exact ⟨m, hm, m1, code.of_mem j hj _ mem⟩
  have co : chainsOut D reg ent T ord =
      (sel (12 * D.n) T.dist 0 (entries D.n ent ord)).length ::
        flat D reg T (sel (12 * D.n) T.dist 0 (entries D.n ent ord)) := rfl
  have fle : (famEnc D.rg).length ≤ 2 * D.n + 1 := by omega
  refine ⟨by omega, ⟨reg, pc, ent, po, T, ord, ⟨code, par, entiff, cert⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [co]
    intro i hi
    cases i with
    | zero => rw [Nat.add_zero, List.getElem_cons_zero]; exact oc
    | succ i =>
      rw [List.length_cons] at hi
      rw [List.getElem_cons_succ, show O + (i + 1) = O + 1 + i by omega]
      exact oseg i (by omega)
  · rw [co, o61, List.length_cons]; congr 1; omega
  · rw [co, List.length_cons]; omega
  · intro a ha
    rw [fr8 a (by omega) (by omega) (by omega), k7 a ha]

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_chains_spec := @MinDegST.Chains.chk_chains_spec
