-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.NEWL_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:54.514535+00:00
-- url     : https://prove2.me/submissions/741741a8-ff30-407e-99b0-7aa036b0c78e

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.exec_fin (st : Stmt) (h : st.NoLoop) (s : MState) : Exec st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec.ins i s h
  | seq a b iha ihb => exact Exec.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt.fin Stmt.steps
    split_ifs with hc
    · exact Exec.iteT hc (iha h.1 _)
    · exact Exec.iteF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.exec_fin (st : Stmt2) (h : st.NoLoop) (s : MState) : Exec2 st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec2.ins i s h
  | seq a b iha ihb => exact Exec2.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteT hc (iha h.1 _)
    · exact Exec2.iteF hc (ihb h.2 _)
  | iteR r a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteRT hc (iha h.1 _)
    · exact Exec2.iteRF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.forLoop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (N cost : ℕ)
    (hc : ∀ j s, Inv j s → s.core.ptrs x = N ∧ s.core.ptrs y = j)
    (hstep : ∀ j < N, ∀ s, Inv j s → Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv N sT ∧ s' = tick sT) (N * (cost + 2) + 1) := by
  refine Runs.loop Inv N cost (fun j hj s hs => ⟨?_, hstep j hj s hs⟩) (fun s hs => ?_) s h0
  · obtain ⟨h1, h2⟩ := hc j s hs; rw [h1, h2]; push_cast; omega
  · obtain ⟨h1, h2⟩ := hc N s hs; rw [h1, h2]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_le {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c c' : ℕ}
    (h : Runs b (ains i s) Q c) (hc : c + 1 ≤ c') : Runs (.seq (.ins i) b) s Q c' :=
  (Runs.ins_seq hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_le {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) (hc : c1 + c2 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.steps_le_msteps (st : Stmt2) (s : MState) : st.steps s ≤ st.msteps := by
  induction st generalizing s with
  | ins i => simp [Stmt2.steps, Stmt2.msteps]
  | seq a b iha ihb => simp only [Stmt2.steps, Stmt2.msteps]; exact Nat.add_le_add (iha s) (ihb _)
  | loop x y b ih => simp [Stmt2.steps, Stmt2.msteps]
  | ite x y a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
  | iteR r a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma card_nbhd_le (Δ : ℕ) {C T : Finset V} (hdeg : ∀ i ∈ C, ((T.filter (adj i)).erase i).card ≤ Δ) :
    (nbhd adj C T \ C).card ≤ Δ * C.card := by
  have hsub : nbhd adj C T \ C ⊆ C.biUnion (fun i => (T.filter (adj i)).erase i) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    rcases (Finset.mem_filter.1 hj.1).2 with h | ⟨a, ha, hab⟩
    · exact absurd h hj.2
    · refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨?_, ?_⟩⟩
      · rintro rfl; exact hj.2 ha
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj.1).1, hab⟩
  calc (nbhd adj C T \ C).card ≤ (C.biUnion (fun i => (T.filter (adj i)).erase i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ C, ((T.filter (adj i)).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ C, Δ := Finset.sum_le_sum hdeg
    _ = Δ * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_eq (L : List ℤ) (i : ℕ) (hi : i < L.length) : L[i]! = L[i] := by
  simp [hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mem_take_succ' (L : List ℤ) (x : ℤ) (i : ℕ) (hi : i < L.length) :
    x ∈ L.take (i + 1) ↔ x ∈ L.take i ∨ L[i]! = x := by
  rw [List.take_succ_eq_append_getElem hi, gb_eq L i hi]
  simp only [List.mem_append, List.mem_singleton, eq_comm]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma app_get (L : List ℤ) (x : ℤ) (i : ℕ) (hi : i < L.length) : (L ++ [x])[i]! = L[i]! := by
  rw [gb_eq _ _ (by simp; omega), gb_eq _ _ hi, List.getElem_append_left]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma app_get_last (L : List ℤ) (x : ℤ) : (L ++ [x])[L.length]! = x := by
  rw [gb_eq _ _ (by simp)]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma fm_eq (l : List ℕ) : List.flatMap (fun a : ℕ => ([((a : ℕ) : ℤ)] : List ℤ)) l =
    List.map (fun a : ℕ => ((a : ℕ) : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_eq (im : ℤ → ℤ) (q : ℤ) :
    sitesL im q = (List.range (im q).toNat).map (fun r : ℕ => im (q + 1 + r)) := by
  unfold sitesL
  simp
  rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_len (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  rw [sitesL_eq]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_get (im : ℤ → ℤ) (q : ℤ) (r : ℕ) (hr : r < (im q).toNat) :
    (sitesL im q)[r]! = im (q + 1 + r) := by
  rw [gb_eq _ _ (by rw [sitesL_len]; exact hr)]
  simp only [sitesL_eq, List.getElem_map, List.getElem_range]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma take_foldl_succ' {α : Type} (f : List ℤ → α → List ℤ) (ys : List α) [Inhabited α] (L0 : List ℤ) (r : ℕ)
    (hr : r < ys.length) : (ys.take (r + 1)).foldl f L0 = f ((ys.take r).foldl f L0) ys[r]! := by
  rw [List.take_succ_eq_append_getElem hr, List.foldl_append]
  simp [hr]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MEMb_noLoop : MEMb.NoLoop := by simp [MEMb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MEMb_steps (y : MState) : MEMb.steps y ≤ 7 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [MEMb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MEMb_fin (y : MState) :
    let u := MEMb.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧
    (∀ q, q ≠ 730 → q ≠ 732 → q ≠ 733 → q ≠ 734 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 734 = y.core.ptrs 734 + 1 ∧ u.core.ptrs 732 = y.core.ptrs 732 + 1 ∧
    u.core.ptrs 730 = if y.intMem (y.core.ptrs 732) = y.core.ptrs 731 then 1 else y.core.ptrs 730 := by
  intro u
  have E : u = MEMb.fin y := rfl
  simp only [MEMb, sq, Stmt2.fin, ild, pin, ps, skp, pcp] at E
  by_cases h1 : y.intMem (y.core.ptrs 732) ≤ y.core.ptrs 731
  · by_cases h2 : y.core.ptrs 731 ≤ y.intMem (y.core.ptrs 732)
    · have he : y.intMem (y.core.ptrs 732) = y.core.ptrs 731 := le_antisymm h1 h2
      simp [Function.update_apply, h1, h2] at E
      rw [E]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all <;> omega
    · simp [Function.update_apply, h1, h2] at E
      rw [E]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all <;> omega
  · simp [Function.update_apply, h1] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MEMSloop_run (t : MState) (L : ℕ) (Lst : List ℤ) (A v f0 : ℤ)
    (hL1 : L ≠ 730) (hL2 : L ≠ 732) (hL3 : L ≠ 733) (hL4 : L ≠ 734)
    (hLen : t.core.ptrs L = Lst.length) (h734 : t.core.ptrs 734 = 0) (h732 : t.core.ptrs 732 = A)
    (h730 : t.core.ptrs 730 = f0) (h731 : t.core.ptrs 731 = v)
    (hLst : ∀ i < Lst.length, t.intMem (A + i) = Lst[i]!) :
    Runs (.loop L 734 MEMb) t (fun u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 730 → q ≠ 732 → q ≠ 733 → q ≠ 734 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 730 = if v ∈ Lst then 1 else f0) (Lst.length * (7 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun i u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 730 → q ≠ 732 → q ≠ 733 → q ≠ 734 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 734 = i ∧ u.core.ptrs 732 = A + i ∧ u.core.ptrs 730 = if v ∈ Lst.take i then 1 else f0
  have h0 : Inv 0 t := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, h734, by rw [h732]; simp,
    by rw [h730]; simp⟩
  refine (Runs.forLoop (x := L) (y := 734) (b := MEMb) Inv Lst.length 7
    (fun i u hu => ⟨by rw [hu.2.2.2.2.2.1 L hL1 hL2 hL3 hL4, hLen], hu.2.2.2.2.2.2.1⟩)
    (fun i hi u hu => ?_) t h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨ui, um, ur, uo, ud, up, u734, u732, u730⟩ := hu
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := MEMb_fin (tick u)
    refine Runs.of_fin MEMb_noLoop ?_ (MEMb_steps _)
    refine ⟨by rw [tick_intMem, c1, tick_intMem, ui], by rw [tick_mem, c2, tick_mem, um],
      by rw [tick_regs, c3, tick_regs, ur], by rw [tick_output, c4, tick_output, uo],
      by rw [tick_durations, c5, tick_durations, ud], fun q a b c d => ?_, ?_, ?_, ?_⟩
    · rw [tick_ptrs, c6 q a b c d, tick_ptrs, up q a b c d]
    · rw [tick_ptrs, c7, tick_ptrs, u734]; push_cast; ring
    · rw [tick_ptrs, c8, tick_ptrs, u732]; push_cast; ring
    · rw [tick_ptrs, c9]
      have e731 := up 731 (by decide) (by decide) (by decide) (by decide)
      simp only [tick_ptrs, tick_intMem, u732, ui, hLst i hi, e731, h731, u730, mem_take_succ' Lst v i hi]
      by_cases ha : v ∈ Lst.take i <;> by_cases hb : Lst[i]! = v <;> simp [ha, hb]
  · obtain ⟨sT, ⟨ui, um, ur, uo, ud, up, -, -, u730⟩, rfl⟩ := hu
    refine ⟨ui, um, ur, uo, ud, fun q a b c d => by rw [tick_ptrs, up q a b c d], ?_⟩
    rw [tick_ptrs, u730, List.take_of_length_le le_rfl]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MEMS_run (t : MState) (a L : ℕ) (Lst : List ℤ)
    (ha1 : a ≠ 730) (ha2 : a ≠ 732) (ha3 : a ≠ 733) (ha4 : a ≠ 734)
    (hL1 : L ≠ 730) (hL2 : L ≠ 732) (hL3 : L ≠ 733) (hL4 : L ≠ 734)
    (hLen : t.core.ptrs L = Lst.length)
    (hLst : ∀ i < Lst.length, t.intMem (t.core.ptrs a + i) = Lst[i]!) :
    Runs (MEMS a L) t (fun u => u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧
      u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 730 → q ≠ 732 → q ≠ 733 → q ≠ 734 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 730 = if t.core.ptrs 731 ∈ Lst then 1 else t.core.ptrs 730) (Lst.length * 9 + 3) := by
  show Runs (.seq (pcp 732 a) (.seq (ps 734 0) (.loop L 734 MEMb))) _ _ _
  refine Runs.ins_le (i := .core (.pcopy 732 a)) trivial ?_ (c := 1 + (Lst.length * (7 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 734 0)) trivial ?_ (c := (Lst.length * (7 + 2) + 1)) (by omega)
  set t2 := ains (.core (.pset 734 0)) (ains (.core (.pcopy 732 a)) t) with ht2
  have t2p : ∀ q, q ≠ 732 → q ≠ 734 → t2.core.ptrs q = t.core.ptrs q := by
    intro q h1 h2; simp [ht2, Function.update_apply, h1, h2]
  have hS := MEMSloop_run t2 L Lst (t.core.ptrs a) (t.core.ptrs 731) (t.core.ptrs 730) hL1 hL2 hL3 hL4
    (by rw [t2p L hL2 hL4, hLen]) (by simp [ht2]) (by simp [ht2, Function.update_apply, ha4])
    (t2p 730 (by decide) (by decide)) (t2p 731 (by decide) (by decide)) (by simp only [ht2, ains_pset, ains_pcopy]; exact hLst)
  refine hS.mono (fun u hu => ?_) le_rfl
  obtain ⟨ui, um, ur, uo, ud, up, u730⟩ := hu
  refine ⟨by rw [ui]; simp [ht2], by rw [um]; simp [ht2], by rw [ur]; simp [ht2], by rw [uo]; simp [ht2],
    by rw [ud]; simp [ht2], fun q h1 h2 h3 h4 => by rw [up q h1 h2 h3 h4, t2p q h2 h4], u730⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma MEMS_mid (t u : MState) (v f : ℤ) (a L : ℕ) (Lst : List ℤ) (hu : Mid t u v f)
    (ha1 : a ≠ 730) (ha0 : a ≠ 731) (ha2 : a ≠ 732) (ha3 : a ≠ 733) (ha4 : a ≠ 734)
    (hL1 : L ≠ 730) (hL0 : L ≠ 731) (hL2 : L ≠ 732) (hL3 : L ≠ 733) (hL4 : L ≠ 734)
    (hLen : t.core.ptrs L = Lst.length)
    (hLst : ∀ i < Lst.length, t.intMem (t.core.ptrs a + i) = Lst[i]!) :
    Runs (MEMS a L) u (fun w => Mid t w v (if v ∈ Lst then 1 else f)) (Lst.length * 9 + 3) := by
  obtain ⟨ui, um, ur, uo, ud, up, u731, u730⟩ := hu
  refine (MEMS_run u a L Lst ha1 ha2 ha3 ha4 hL1 hL2 hL3 hL4 (by rw [up L hL1 hL0 hL2 hL3 hL4, hLen])
    (by rw [ui, up a ha1 ha0 ha2 ha3 ha4]; exact hLst)).mono (fun w hw => ?_) le_rfl
  obtain ⟨wi, wm, wr, wo, wd, wp, w730⟩ := hw
  refine ⟨by rw [wi, ui], by rw [wm, um], by rw [wr, ur], by rw [wo, uo], by rw [wd, ud],
    fun q h1 h0 h2 h3 h4 => by rw [wp q h1 h2 h3 h4, up q h1 h0 h2 h3 h4], by rw [wp 731 (by decide)
    (by decide) (by decide) (by decide), u731], by rw [w730, u731, u730]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ENTT_noLoop : ENTT.NoLoop := by simp [ENTT, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ENTT_steps (y : MState) : ENTT.steps y ≤ 8 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ENTT, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ENTT_fin (y : MState) (h10 : y.core.ptrs 10 = 0) :
    let u := ENTT.fin y
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 716 → q ≠ 728 → q ≠ 729 → q ≠ 735 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 728 = y.core.ptrs 728 + 1 ∧ u.core.ptrs 729 = y.core.ptrs 729 + 1 ∧
    u.core.ptrs 716 = (if y.core.ptrs 730 ≤ 0 then y.core.ptrs 716 + 1 else y.core.ptrs 716) ∧
    u.intMem = (if y.core.ptrs 730 ≤ 0 then
      Function.update y.intMem (y.core.ptrs 708 + y.core.ptrs 716) (y.core.ptrs 731) else y.intMem) := by
  intro u
  have E : u = ENTT.fin y := rfl
  by_cases h1 : y.core.ptrs 730 ≤ 0
  · have h1' : y.core.ptrs 730 ≤ y.core.ptrs 10 := by rw [h10]; exact h1
    simp only [ENTT, sq, Stmt2.fin, pin, pad, ist, skp, if_pos h1'] at E
    simp [Function.update_apply] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Function.update_apply, if_pos h1] <;> split_ifs <;> simp_all <;> omega
  · have h1' : ¬ y.core.ptrs 730 ≤ y.core.ptrs 10 := by rw [h10]; exact h1
    simp only [ENTT, sq, Stmt2.fin, pin, pad, ist, skp, if_neg h1'] at E
    simp [Stmt2.fin, Function.update_apply] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Function.update_apply, if_neg h1] <;> split_ifs <;> simp_all <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ENT_run (t : MState) (C F E acc : List ℤ) (NL : ℤ)
    (h10 : t.core.ptrs 10 = 0) (h708 : t.core.ptrs 708 = NL)
    (h741 : t.core.ptrs 741 = C.length) (h743 : t.core.ptrs 743 = F.length) (h745 : t.core.ptrs 745 = E.length)
    (h716 : t.core.ptrs 716 = acc.length)
    (hC : ∀ i < C.length, t.intMem (t.core.ptrs 740 + i) = C[i]!)
    (hF : ∀ i < F.length, t.intMem (t.core.ptrs 742 + i) = F[i]!)
    (hE : ∀ i < E.length, t.intMem (t.core.ptrs 744 + i) = E[i]!)
    (hacc : ∀ i < acc.length, t.intMem (NL + i) = acc[i]!) :
    Runs ENT t (fun w => w.core.mem = t.core.mem ∧ w.core.regs = t.core.regs ∧ w.output = t.output ∧
      w.durations = t.durations ∧ (∀ q, q ∉ ENTp → w.core.ptrs q = t.core.ptrs q) ∧
      w.core.ptrs 728 = t.core.ptrs 728 + 1 ∧ w.core.ptrs 729 = t.core.ptrs 729 + 1 ∧
      w.core.ptrs 716 = (nlStep C F E acc (t.intMem (t.core.ptrs 728))).length ∧
      (∀ a, a ≠ NL + acc.length → w.intMem a = t.intMem a) ∧
      (∀ i < (nlStep C F E acc (t.intMem (t.core.ptrs 728))).length,
        w.intMem (NL + i) = (nlStep C F E acc (t.intMem (t.core.ptrs 728)))[i]!))
      ((C.length + F.length + E.length + acc.length) * 9 + 24) := by
  set v := t.intMem (t.core.ptrs 728) with hv
  show Runs (.seq (ild 731 728) (.seq (ps 730 0) (.seq (MEMS 740 741) (.seq (MEMS 742 743)
    (.seq (MEMS 744 745) (.seq (MEMS 708 716) ENTT)))))) _ _ _
  refine Runs.ins_le (i := .integerLoad 731 728) trivial ?_
    (c := 1 + ((C.length * 9 + 3) + ((F.length * 9 + 3) + ((E.length * 9 + 3) + ((acc.length * 9 + 3) + 8)))))
    (by nlinarith)
  refine Runs.ins_le (i := .core (.pset 730 0)) trivial ?_
    (c := ((C.length * 9 + 3) + ((F.length * 9 + 3) + ((E.length * 9 + 3) + ((acc.length * 9 + 3) + 8)))))
    (by omega)
  set t2 := ains (.core (.pset 730 0)) (ains (.integerLoad 731 728) t) with ht2
  have m0 : Mid t t2 v 0 := by
    refine ⟨by simp [ht2], by simp [ht2], by simp [ht2], by simp [ht2], by simp [ht2],
      fun q h1 h0 _ _ _ => by simp [ht2, Function.update_apply, h1, h0], by simp [ht2, hv], by simp [ht2]⟩
  refine Runs.seq_le (MEMS_mid t t2 v 0 740 741 C m0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h741 hC) (fun u1 h1 => ?_) le_rfl
  refine Runs.seq_le (MEMS_mid t u1 v _ 742 743 F h1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h743 hF) (fun u2 h2 => ?_) le_rfl
  refine Runs.seq_le (MEMS_mid t u2 v _ 744 745 E h2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h745 hE) (fun u3 h3 => ?_) le_rfl
  refine Runs.seq_le (MEMS_mid t u3 v _ 708 716 acc h3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h716 (by rw [h708]; exact hacc))
    (fun u4 h4 => ?_) le_rfl
  obtain ⟨ui, um, ur, uo, ud, up, u731, u730⟩ := h4
  have u10 : u4.core.ptrs 10 = 0 := by rw [up 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := ENTT_fin u4 u10
  refine Runs.of_fin ENTT_noLoop ?_ (ENTT_steps _)
  have e : ∀ q, q ∉ ENTp → u4.core.ptrs q = t.core.ptrs q := fun q hq => by
    simp only [ENTp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact up q hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.1
  have e728 := up 728 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e729 := up 729 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e716 := up 716 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e708 := up 708 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hflag : u4.core.ptrs 730 ≤ 0 ↔ ¬ (v ∈ C ∨ v ∈ F ∨ v ∈ E ∨ v ∈ acc) := by
    rw [u730]; by_cases a1 : v ∈ C <;> by_cases a2 : v ∈ F <;> by_cases a3 : v ∈ E <;>
      by_cases a4 : v ∈ acc <;> simp [a1, a2, a3, a4]
  refine ⟨by rw [c1, um], by rw [c2, ur], by rw [c3, uo], by rw [c4, ud], fun q hq => ?_,
    by rw [c6, e728], by rw [c7, e729], ?_, fun a ha => ?_, fun i hi => ?_⟩
  · have : q ≠ 716 ∧ q ≠ 728 ∧ q ≠ 729 ∧ q ≠ 735 := by
      simp only [ENTp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
    rw [c5 q this.1 this.2.1 this.2.2.1 this.2.2.2, e q hq]
  · by_cases hm : v ∈ C ∨ v ∈ F ∨ v ∈ E ∨ v ∈ acc
    · rw [c8, if_neg (fun h => (hflag.1 h) hm), e716, h716, nlStep, if_pos hm]
    · rw [c8, if_pos (hflag.2 hm), e716, h716, nlStep, if_neg hm]; simp
  · by_cases hm : v ∈ C ∨ v ∈ F ∨ v ∈ E ∨ v ∈ acc
    · rw [c9, if_neg (fun h => (hflag.1 h) hm), ui]
    · rw [c9, if_pos (hflag.2 hm), Function.update_apply, if_neg (by rw [e708, e716, h708, h716]; exact ha), ui]
  · by_cases hm : v ∈ C ∨ v ∈ F ∨ v ∈ E ∨ v ∈ acc
    · have hn : nlStep C F E acc v = acc := by rw [nlStep, if_pos hm]
      rw [hn] at hi ⊢
      rw [c9, if_neg (fun h => (hflag.1 h) hm), ui, hacc i hi]
    · have hn : nlStep C F E acc v = acc ++ [v] := by rw [nlStep, if_neg hm]
      rw [hn] at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      rw [c9, if_pos (hflag.2 hm), e708, e716, h708, h716, ui]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_apply, if_neg (by omega), app_get acc v i hi, hacc i hi]
      · rw [Function.update_apply, if_pos rfl, app_get_last, u731]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma nlStep_len (C F E acc : List ℤ) (t : ℤ) :
    acc.length ≤ (nlStep C F E acc t).length ∧ (nlStep C F E acc t).length ≤ acc.length + 1 := by
  unfold nlStep; split_ifs <;> simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma foldl_nlStep_len (C F E ys acc : List ℤ) :
    acc.length ≤ (ys.foldl (nlStep C F E) acc).length ∧
      (ys.foldl (nlStep C F E) acc).length ≤ acc.length + ys.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons a ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := nlStep_len C F E acc a
    have h2 := ih (nlStep C F E acc a)
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_len (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_get (im : ℤ → ℤ) (SC SB x : ℤ) (j : ℕ) (hj : j < (im (SC + x)).toNat) :
    (siteEnt im SC SB x)[j]! = im (im (SB + x) + j) := by
  rw [gb_eq _ _ (by rw [siteEnt_len]; exact hj)]
  have e : siteEnt im SC SB x = (List.range (im (SC + x)).toNat).map (fun j : ℕ => im (im (SB + x) + j)) := by
    unfold siteEnt; simp [List.flatMap_singleton', List.map_map, Function.comp_def]; rw [fm_eq, List.map_map]; rfl
  simp only [e, List.getElem_map, List.getElem_range]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SITE_run (t : MState) (C F E acc : List ℤ) (NL : ℤ) (cap Ld : ℕ)
    (h10 : t.core.ptrs 10 = 0) (h708 : t.core.ptrs 708 = NL)
    (h741 : t.core.ptrs 741 = C.length) (h743 : t.core.ptrs 743 = F.length) (h745 : t.core.ptrs 745 = E.length)
    (h716 : t.core.ptrs 716 = acc.length)
    (hC : ∀ i < C.length, t.intMem (t.core.ptrs 740 + i) = C[i]! ∧ Out NL cap (t.core.ptrs 740 + i))
    (hF : ∀ i < F.length, t.intMem (t.core.ptrs 742 + i) = F[i]! ∧ Out NL cap (t.core.ptrs 742 + i))
    (hE : ∀ i < E.length, t.intMem (t.core.ptrs 744 + i) = E[i]! ∧ Out NL cap (t.core.ptrs 744 + i))
    (hacc : ∀ i < acc.length, t.intMem (NL + i) = acc[i]!)
    (hc0 : 0 ≤ t.intMem (t.core.ptrs 701 + t.intMem (t.core.ptrs 724)))
    (hcL : t.intMem (t.core.ptrs 701 + t.intMem (t.core.ptrs 724)) ≤ Ld)
    (hcap : acc.length + Ld ≤ cap)
    (hent : ∀ j : ℤ, 0 ≤ j → j < t.intMem (t.core.ptrs 701 + t.intMem (t.core.ptrs 724)) →
      Out NL cap (t.intMem (t.core.ptrs 702 + t.intMem (t.core.ptrs 724)) + j)) :
    Runs SITE t (fun w => w.core.mem = t.core.mem ∧ w.core.regs = t.core.regs ∧ w.output = t.output ∧
      w.durations = t.durations ∧ (∀ q, q ∉ SITEp → w.core.ptrs q = t.core.ptrs q) ∧
      w.core.ptrs 724 = t.core.ptrs 724 + 1 ∧ w.core.ptrs 723 = t.core.ptrs 723 + 1 ∧
      w.core.ptrs 716 = ((siteEnt t.intMem (t.core.ptrs 701) (t.core.ptrs 702)
        (t.intMem (t.core.ptrs 724))).foldl (nlStep C F E) acc).length ∧
      (∀ a, Out NL cap a → w.intMem a = t.intMem a) ∧
      (∀ i < ((siteEnt t.intMem (t.core.ptrs 701) (t.core.ptrs 702)
        (t.intMem (t.core.ptrs 724))).foldl (nlStep C F E) acc).length,
        w.intMem (NL + i) = ((siteEnt t.intMem (t.core.ptrs 701) (t.core.ptrs 702)
          (t.intMem (t.core.ptrs 724))).foldl (nlStep C F E) acc)[i]!))
      (Ld * ((C.length + F.length + E.length + cap) * 9 + 24 + 2) + 9) := by
  set im := t.intMem with him
  set x := im (t.core.ptrs 724) with hx
  set SC := t.core.ptrs 701 with hSC
  set SB := t.core.ptrs 702 with hSB
  set cnt := (im (SC + x)).toNat with hcnt
  set ents := siteEnt im SC SB x with hents
  have hel : ents.length = cnt := siteEnt_len _ _ _ _
  have hcntz : im (SC + x) = (cnt : ℤ) := by rw [hcnt, Int.toNat_of_nonneg hc0]
  have hcntL : cnt ≤ Ld := by omega
  set ce := (C.length + F.length + E.length + cap) * 9 + 24 with hce
  show Runs (.seq (ild 725 724) (.seq (pad 726 701 725) (.seq (ild 727 726) (.seq (pad 726 702 725)
    (.seq (ild 728 726) (.seq (ps 729 0) (.seq (.loop 727 729 ENT) (.seq (pin 724) (pin 723))))))))) _ _ _
  have hmul : cnt * (ce + 2) ≤ Ld * (ce + 2) := Nat.mul_le_mul_right _ hcntL
  refine Runs.ins_le (i := .integerLoad 725 724) trivial ?_ (c := 5 + ((cnt * (ce + 2) + 1) + 2)) (by omega)
  refine Runs.ins_le (i := .pointerAdd 726 701 725) trivial ?_ (c := 4 + ((cnt * (ce + 2) + 1) + 2)) (by omega)
  refine Runs.ins_le (i := .integerLoad 727 726) trivial ?_ (c := 3 + ((cnt * (ce + 2) + 1) + 2)) (by omega)
  refine Runs.ins_le (i := .pointerAdd 726 702 725) trivial ?_ (c := 2 + ((cnt * (ce + 2) + 1) + 2)) (by omega)
  refine Runs.ins_le (i := .integerLoad 728 726) trivial ?_ (c := 1 + ((cnt * (ce + 2) + 1) + 2)) (by omega)
  refine Runs.ins_le (i := .core (.pset 729 0)) trivial ?_ (c := ((cnt * (ce + 2) + 1) + 2)) (by omega)
  set t6 := ains (.core (.pset 729 0)) (ains (.integerLoad 728 726) (ains (.pointerAdd 726 702 725)
    (ains (.integerLoad 727 726) (ains (.pointerAdd 726 701 725) (ains (.integerLoad 725 724) t))))) with ht6
  have t6i : t6.intMem = im := by simp [ht6, him]
  have t6p : ∀ q, q ∉ SITEp → t6.core.ptrs q = t.core.ptrs q := by
    intro q hq
    have : q ≠ 725 ∧ q ≠ 726 ∧ q ≠ 727 ∧ q ≠ 728 ∧ q ≠ 729 := by
      simp only [SITEp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
    simp [ht6, Function.update_apply, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  have t6_727 : t6.core.ptrs 727 = cnt := by simp [ht6, Function.update_apply, ← hx, ← hSC]; exact hcntz
  have t6_728 : t6.core.ptrs 728 = im (SB + x) := by simp [ht6, Function.update_apply, him, hx, hSB]
  have t6_729 : t6.core.ptrs 729 = 0 := by simp [ht6]
  have t6_724 : t6.core.ptrs 724 = t.core.ptrs 724 := by simp [ht6, Function.update_apply]
  have t6_723 : t6.core.ptrs 723 = t.core.ptrs 723 := by simp [ht6, Function.update_apply]
  have t6_716 : t6.core.ptrs 716 = acc.length := by simp [ht6, Function.update_apply, h716]
  let Inv : ℕ → MState → Prop := fun j u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧ (∀ q, q ∉ SITEp → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 727 = cnt ∧ u.core.ptrs 729 = j ∧ u.core.ptrs 728 = im (SB + x) + j ∧
    u.core.ptrs 724 = t.core.ptrs 724 ∧ u.core.ptrs 723 = t.core.ptrs 723 ∧
    u.core.ptrs 716 = ((ents.take j).foldl (nlStep C F E) acc).length ∧
    (∀ a, Out NL cap a → u.intMem a = im a) ∧
    (∀ i < ((ents.take j).foldl (nlStep C F E) acc).length,
      u.intMem (NL + i) = ((ents.take j).foldl (nlStep C F E) acc)[i]!)
  have h0 : Inv 0 t6 := ⟨by simp [ht6], by simp [ht6], by simp [ht6], by simp [ht6], t6p, t6_727, t6_729,
    by rw [t6_728]; simp, t6_724, t6_723, by simp [t6_716], fun a _ => by rw [t6i],
    fun i hi => by simp only [List.take_zero, List.foldl_nil] at hi ⊢; rw [t6i]; exact hacc i hi⟩
  refine Runs.seq_le (Runs.forLoop (x := 727) (y := 729) (b := ENT) Inv cnt ce
    (fun j u hu => ⟨hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1⟩) (fun j hj u hu => ?_) t6 h0) (fun u hu => ?_) le_rfl
  · obtain ⟨um, ur, uo, ud, up, u727, u729, u728, u724, u723, u716, ui, uL⟩ := hu
    set accj := (ents.take j).foldl (nlStep C F E) acc with haccj
    have hlenj : accj.length ≤ acc.length + j := by
      have := (foldl_nlStep_len C F E (ents.take j) acc).2
      rw [← haccj, List.length_take] at this; omega
    have upq : ∀ q, q ∉ SITEp → (tick u).core.ptrs q = t.core.ptrs q := fun q hq => by rw [tick_ptrs, up q hq]
    have hRun := ENT_run (tick u) C F E accj NL (by rw [upq 10 (by decide), h10])
      (by rw [upq 708 (by decide), h708]) (by rw [upq 741 (by decide), h741]) (by rw [upq 743 (by decide), h743])
      (by rw [upq 745 (by decide), h745]) (by rw [tick_ptrs, u716])
      (fun i hi => by rw [tick_intMem, upq 740 (by decide), ui _ (hC i hi).2]; exact (hC i hi).1)
      (fun i hi => by rw [tick_intMem, upq 742 (by decide), ui _ (hF i hi).2]; exact (hF i hi).1)
      (fun i hi => by rw [tick_intMem, upq 744 (by decide), ui _ (hE i hi).2]; exact (hE i hi).1)
      (by rw [tick_intMem]; exact uL)
    have hv : (tick u).intMem ((tick u).core.ptrs 728) = ents[j]! := by
      rw [tick_intMem, tick_ptrs, u728, ui _ (hent j (by omega) (by rw [hcntz]; exact_mod_cast hj)),
        hents, siteEnt_get _ _ _ _ j (by omega)]
    rw [hv] at hRun
    have hstep : (ents.take (j + 1)).foldl (nlStep C F E) acc = nlStep C F E accj ents[j]! :=
      take_foldl_succ' (nlStep C F E) ents acc j (by omega)
    refine hRun.mono (fun w hw => ?_) (by
      have : accj.length ≤ cap := by omega
      rw [hce]; omega)
    obtain ⟨wm, wr, wo, wd, wp, w728, w729, w716, wi, wL⟩ := hw
    rw [← hstep] at w716 wL
    have hpe : ∀ q, q ∉ SITEp → q ∉ ENTp := fun q hq h => hq (by
      simp only [ENTp, SITEp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega)
    refine ⟨by rw [tick_mem, wm, tick_mem, um], by rw [tick_regs, wr, tick_regs, ur],
      by rw [tick_output, wo, tick_output, uo], by rw [tick_durations, wd, tick_durations, ud],
      fun q hq => by rw [tick_ptrs, wp q (hpe q hq), upq q hq], ?_, ?_, ?_, ?_, ?_, ?_,
      fun a ha => ?_, fun i hi => by rw [tick_intMem, wL i hi]⟩
    · rw [tick_ptrs, wp 727 (by decide), tick_ptrs, u727]
    · rw [tick_ptrs, w729, tick_ptrs, u729]; push_cast; ring
    · rw [tick_ptrs, w728, tick_ptrs, u728]; push_cast; ring
    · rw [tick_ptrs, wp 724 (by decide), tick_ptrs, u724]
    · rw [tick_ptrs, wp 723 (by decide), tick_ptrs, u723]
    · rw [tick_ptrs, w716]
    · have hne : a ≠ NL + accj.length := by
        intro h; subst h; rcases ha with h | h
        · omega
        · have : accj.length < cap := by omega
          omega
      rw [tick_intMem, wi a hne, tick_intMem, ui a ha]
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, -, -, u724, u723, u716, ui, uL⟩, rfl⟩ := hu
    have htk : ents.take cnt = ents := List.take_of_length_le (by omega)
    rw [htk] at u716 uL
    refine Runs.ins_le (i := .core (.pinc 724)) trivial ?_ (c := 1) le_rfl
    refine Runs.ins (i := .core (.pinc 723)) trivial ?_
    refine ⟨by simp [um], by simp [ur], by simp [uo], by simp [ud], fun q hq => ?_, ?_, ?_, ?_,
      fun a ha => by simp [ui a ha], fun i hi => by simp [uL i hi]⟩
    · have : q ≠ 723 ∧ q ≠ 724 := by
        simp only [SITEp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
      simp [Function.update_apply, this.1, this.2, up q hq]
    · simp [Function.update_apply, u724]
    · simp [Function.update_apply, u723]
    · simp [Function.update_apply, u716]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_eq (im : ℤ → ℤ) (SC SB x : ℤ) :
    siteEnt im SC SB x = (List.range (im (SC + x)).toNat).map (fun j : ℕ => im (im (SB + x) + j)) := by
  unfold siteEnt; simp [List.flatMap_singleton', List.map_map, Function.comp_def]; rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_congr (im im' : ℤ → ℤ) (SC SB x : ℤ) (h1 : im (SC + x) = im' (SC + x))
    (h2 : im (SB + x) = im' (SB + x))
    (h3 : ∀ j : ℤ, 0 ≤ j → j < im (SC + x) → im (im (SB + x) + j) = im' (im (SB + x) + j)) :
    siteEnt im SC SB x = siteEnt im' SC SB x := by
  rw [siteEnt_eq, siteEnt_eq, ← h1, ← h2]
  refine List.map_congr_left fun j hj => h3 j (by omega) ?_
  have := List.mem_range.1 hj; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ITEf_noLoop : ITEf.NoLoop := by simp [ITEf, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ITEf_steps (y : MState) : ITEf.steps y ≤ 4 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ITEf, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ITEf_fin (y : MState) (h10 : y.core.ptrs 10 = 0) :
    let u := ITEf.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 721 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 721 = recOf (y.core.ptrs 700) (y.core.ptrs 720) := by
  intro u
  have E : u = ITEf.fin y := rfl
  unfold recOf
  by_cases h1 : y.core.ptrs 720 ≤ 0
  · by_cases h2 : 0 ≤ y.core.ptrs 720
    · have he : y.core.ptrs 720 = 0 := le_antisymm h1 h2
      simp [ITEf, Stmt2.fin, h10, h1, h2, Function.update_apply] at E
      rw [E]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by simp [Function.update_apply, hq], by simp [Function.update_apply, he]⟩
    · have he : y.core.ptrs 720 ≠ 0 := by omega
      simp [ITEf, Stmt2.fin, h10, h1, h2, Function.update_apply] at E
      rw [E]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by simp [Function.update_apply, hq], by simp [Function.update_apply, he]⟩
  · have he : y.core.ptrs 720 ≠ 0 := by omega
    simp [ITEf, Stmt2.fin, h10, h1, Function.update_apply] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by simp [Function.update_apply, hq], by simp [Function.update_apply, he]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem NEWL_run (s : MState) (rA SC SB NL : ℤ) (f : ℤ) (C F E : List ℤ) (Ls Ld cap : ℕ)
    (h700 : s.core.ptrs 700 = rA) (h701 : s.core.ptrs 701 = SC) (h702 : s.core.ptrs 702 = SB)
    (h708 : s.core.ptrs 708 = NL) (h720 : s.core.ptrs 720 = f) (h10 : s.core.ptrs 10 = 0)
    (h741 : s.core.ptrs 741 = C.length) (h743 : s.core.ptrs 743 = F.length) (h745 : s.core.ptrs 745 = E.length)
    (hC : ∀ i < C.length, s.intMem (s.core.ptrs 740 + i) = C[i]!)
    (hF : ∀ i < F.length, s.intMem (s.core.ptrs 742 + i) = F[i]!)
    (hE : ∀ i < E.length, s.intMem (s.core.ptrs 744 + i) = E[i]!)
    (hsz : 0 ≤ s.intMem (recOf rA f) ∧ s.intMem (recOf rA f) ≤ Ls)
    (hcnt : ∀ x ∈ sitesL s.intMem (recOf rA f), 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ Ld)
    (hcap : Ls * Ld ≤ cap)
    (hCo : ∀ i < C.length, Out NL cap (s.core.ptrs 740 + i))
    (hFo : ∀ i < F.length, Out NL cap (s.core.ptrs 742 + i))
    (hEo : ∀ i < E.length, Out NL cap (s.core.ptrs 744 + i))
    (hro : ∀ r : ℤ, 0 ≤ r → r ≤ Ls → Out NL cap (recOf rA f + r))
    (hio : ∀ x ∈ sitesL s.intMem (recOf rA f), Out NL cap (SC + x) ∧ Out NL cap (SB + x) ∧
        ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → Out NL cap (s.intMem (SB + x) + j)) :
    Runs NEWL s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ NEWLp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ a, (a < NL ∨ NL + cap ≤ a) → u.intMem a = s.intMem a) ∧
      u.core.ptrs 716 = (newLm s.intMem rA SC SB C F E f).length ∧
      (newLm s.intMem rA SC SB C F E f).length ≤ Ls * Ld ∧
      ∀ i < (newLm s.intMem rA SC SB C F E f).length,
        u.intMem (NL + i) = (newLm s.intMem rA SC SB C F E f)[i]!)
      (Ls * (Ld * ((C.length + F.length + E.length + cap) * 9 + 24 + 2) + 9 + 2) + 12) := by
  set im := s.intMem with him
  set rec := recOf rA f with hrec
  set N := (im rec).toNat with hN
  have hNz : im rec = (N : ℤ) := by rw [hN, Int.toNat_of_nonneg hsz.1]
  have hNL : N ≤ Ls := by omega
  set sites := sitesL im rec with hsites
  have hsl : sites.length = N := sitesL_len _ _
  set G : List ℤ → ℤ → List ℤ := fun acc x => (siteEnt im SC SB x).foldl (nlStep C F E) acc with hG
  have hnew : newLm im rA SC SB C F E f = sites.foldl G [] := rfl
  rw [hnew]
  set cs := Ld * ((C.length + F.length + E.length + cap) * 9 + 24 + 2) + 9 with hcs
  have hmul : N * (cs + 2) ≤ Ls * (cs + 2) := Nat.mul_le_mul_right _ hNL
  show Runs (.seq ITEf (.seq (ild 722 721) (.seq (ps 716 0) (.seq (ps 723 0) (.seq (pcp 724 721)
    (.seq (pin 724) (.loop 722 723 SITE))))))) _ _ _
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ITEf_fin s h10
  refine Runs.seq_le (Runs.of_fin ITEf_noLoop (Q := fun u => u = ITEf.fin s) rfl (ITEf_steps s))
    (fun u0 hu0 => ?_) (c2 := 5 + (N * (cs + 2) + 1)) (by omega)
  subst hu0
  refine Runs.ins_le (i := .integerLoad 722 721) trivial ?_ (c := 4 + (N * (cs + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 716 0)) trivial ?_ (c := 3 + (N * (cs + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 723 0)) trivial ?_ (c := 2 + (N * (cs + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 724 721)) trivial ?_ (c := 1 + (N * (cs + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pinc 724)) trivial ?_ (c := (N * (cs + 2) + 1)) (by omega)
  set u0 := ITEf.fin s with hu0
  have e721 : u0.core.ptrs 721 = rec := by rw [i7, h700, h720]
  set t5 := ains (.core (.pinc 724)) (ains (.core (.pcopy 724 721)) (ains (.core (.pset 723 0))
    (ains (.core (.pset 716 0)) (ains (.integerLoad 722 721) u0)))) with ht5
  have t5i : t5.intMem = im := by simp [ht5, i1, him]
  have t5p : ∀ q, q ∉ NEWLp → t5.core.ptrs q = s.core.ptrs q := by
    intro q hq
    have : q ≠ 716 ∧ q ≠ 721 ∧ q ≠ 722 ∧ q ≠ 723 ∧ q ≠ 724 := by
      simp only [NEWLp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
    simp [ht5, Function.update_apply, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, i6 q this.2.1]
  let Inv : ℕ → MState → Prop := fun r u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧
    u.output = s.output ∧ u.durations = s.durations ∧ (∀ q, q ∉ NEWLp → u.core.ptrs q = s.core.ptrs q) ∧
    u.core.ptrs 721 = rec ∧ u.core.ptrs 722 = N ∧ u.core.ptrs 723 = r ∧ u.core.ptrs 724 = rec + 1 + r ∧
    u.core.ptrs 716 = ((sites.take r).foldl G []).length ∧ ((sites.take r).foldl G []).length ≤ r * Ld ∧
    (∀ a, Out NL cap a → u.intMem a = im a) ∧
    (∀ i < ((sites.take r).foldl G []).length, u.intMem (NL + i) = ((sites.take r).foldl G [])[i]!)
  have h0 : Inv 0 t5 := by
    refine ⟨by simp [ht5, i2], by simp [ht5, i3], by simp [ht5, i4], by simp [ht5, i5], t5p,
      by simp [ht5, Function.update_apply, e721], ?_, by simp [ht5], by simp [ht5, Function.update_apply, e721],
      by simp [ht5], by simp, fun a _ => by rw [t5i], fun i hi => by simp at hi⟩
    simp [ht5, Function.update_apply, e721, i1, ← him]; exact hNz
  refine (Runs.forLoop (x := 722) (y := 723) (b := SITE) Inv N cs
    (fun r u hu => ⟨hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1⟩) (fun r hr u hu => ?_) t5 h0).mono
    (fun u hu => ?_) le_rfl
  · obtain ⟨um, ur, uo, ud, up, u721, u722, u723, u724, u716, ulen, ui, uL⟩ := hu
    set accr := (sites.take r).foldl G [] with haccr
    have upq : ∀ q, q ∉ NEWLp → (tick u).core.ptrs q = s.core.ptrs q := fun q hq => by rw [tick_ptrs, up q hq]
    have hxr : sites[r]! ∈ sites := by rw [gb_eq _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨hcx0, hcxL⟩ := hcnt _ hxr
    obtain ⟨oSC, oSB, oE⟩ := hio _ hxr
    have hx : (tick u).intMem ((tick u).core.ptrs 724) = sites[r]! := by
      rw [tick_intMem, tick_ptrs, u724, show rec + 1 + (r : ℤ) = rec + ((r : ℤ) + 1) by ring,
        ui _ (hro _ (by omega) (by omega)), hsites, sitesL_get _ _ r (by omega)]
      congr 1; ring
    have rSC : (tick u).core.ptrs 701 = SC := by rw [upq 701 (by decide), h701]
    have rSB : (tick u).core.ptrs 702 = SB := by rw [upq 702 (by decide), h702]
    have ecnt : (tick u).intMem (SC + sites[r]!) = im (SC + sites[r]!) := by rw [tick_intMem, ui _ oSC]
    have eSB : (tick u).intMem (SB + sites[r]!) = im (SB + sites[r]!) := by rw [tick_intMem, ui _ oSB]
    have hcapr : accr.length + Ld ≤ cap := by
      have : (r + 1) * Ld ≤ Ls * Ld := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this; omega
    have hRun := SITE_run (tick u) C F E accr NL cap Ld (by rw [upq 10 (by decide), h10])
      (by rw [upq 708 (by decide), h708]) (by rw [upq 741 (by decide), h741]) (by rw [upq 743 (by decide), h743])
      (by rw [upq 745 (by decide), h745]) (by rw [tick_ptrs, u716])
      (fun i hi => ⟨by rw [tick_intMem, upq 740 (by decide), ui _ (hCo i hi)]; exact hC i hi,
        by rw [upq 740 (by decide)]; exact hCo i hi⟩)
      (fun i hi => ⟨by rw [tick_intMem, upq 742 (by decide), ui _ (hFo i hi)]; exact hF i hi,
        by rw [upq 742 (by decide)]; exact hFo i hi⟩)
      (fun i hi => ⟨by rw [tick_intMem, upq 744 (by decide), ui _ (hEo i hi)]; exact hE i hi,
        by rw [upq 744 (by decide)]; exact hEo i hi⟩)
      (by rw [tick_intMem]; exact uL) (by rw [hx, rSC, ecnt]; exact hcx0) (by rw [hx, rSC, ecnt]; exact hcxL)
      hcapr (fun j hj0 hj => by rw [hx, rSB, eSB]; rw [hx, rSC, ecnt] at hj; exact oE j hj0 hj)
    have hent : siteEnt (tick u).intMem ((tick u).core.ptrs 701) ((tick u).core.ptrs 702)
        ((tick u).intMem ((tick u).core.ptrs 724)) = siteEnt im SC SB sites[r]! := by
      rw [hx, rSC, rSB]
      refine siteEnt_congr _ _ _ _ _ ecnt eSB (fun j hj0 hj => ?_)
      rw [eSB]; rw [ecnt] at hj; rw [tick_intMem, ui _ (oE j hj0 hj)]
    rw [hent] at hRun
    have hstep : (sites.take (r + 1)).foldl G [] = G accr sites[r]! :=
      take_foldl_succ' G sites [] r (by omega)
    refine hRun.mono (fun w hw => ?_) le_rfl
    obtain ⟨wm, wr, wo, wd, wp, w724, w723, w716, wi, wL⟩ := hw
    have hG' : (siteEnt im SC SB sites[r]!).foldl (nlStep C F E) accr = (sites.take (r + 1)).foldl G [] := by
      rw [hstep]
    rw [hG'] at w716 wL
    have hpe : ∀ q, q ∉ NEWLp → q ∉ SITEp := fun q hq h => hq (by
      simp only [NEWLp, SITEp, Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega)
    refine ⟨by rw [tick_mem, wm, tick_mem, um], by rw [tick_regs, wr, tick_regs, ur],
      by rw [tick_output, wo, tick_output, uo], by rw [tick_durations, wd, tick_durations, ud],
      fun q hq => by rw [tick_ptrs, wp q (hpe q hq), upq q hq], ?_, ?_, ?_, ?_, by rw [tick_ptrs, w716], ?_,
      fun a ha => by rw [tick_intMem, wi a ha, tick_intMem, ui a ha], fun i hi => by rw [tick_intMem, wL i hi]⟩
    · rw [tick_ptrs, wp 721 (by decide), tick_ptrs, u721]
    · rw [tick_ptrs, wp 722 (by decide), tick_ptrs, u722]
    · rw [tick_ptrs, w723, tick_ptrs, u723]; push_cast; ring
    · rw [tick_ptrs, w724, tick_ptrs, u724]; push_cast; ring
    · rw [hstep]
      have h1 := (foldl_nlStep_len C F E (siteEnt im SC SB sites[r]!) accr).2
      rw [siteEnt_len] at h1
      have : (im (SC + sites[r]!)).toNat ≤ Ld := by omega
      show (List.foldl (nlStep C F E) accr (siteEnt im SC SB sites[r]!)).length ≤ (r + 1) * Ld
      rw [add_mul, one_mul]; omega
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, -, -, -, u716, ulen, ui, uL⟩, rfl⟩ := hu
    have htk : sites.take N = sites := List.take_of_length_le (by omega)
    rw [htk] at u716 ulen uL
    refine ⟨um, ur, uo, ud, fun q hq => by rw [tick_ptrs, up q hq], fun a ha => ui a ha,
      by rw [tick_ptrs, u716], ?_, fun i hi => uL i hi⟩
    exact ulen.trans (Nat.mul_le_mul_right _ hNL)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma recOf_mem (rA : ℤ) (S : List ℤ) (f : ℤ) (hf : f ∈ insert (0 : ℤ) S.toFinset) : recOf rA f ∈ rA :: S := by
  unfold recOf
  split_ifs with h
  · exact List.mem_cons_self
  · rcases Finset.mem_insert.1 hf with h' | h'
    · exact absurd h' h
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma sitesL_length (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  simp [sitesL]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_length (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma deg_adjZ {n : ℕ} (im : ℤ → ℤ) (k d : ℕ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hrecK : ∀ q ∈ rA :: S, 0 ≤ im q ∧ im q ≤ k)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ sitesL im t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ im (SC + x) ∧ im (SC + x) ≤ d) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i).card ≤ k * d + 1 := by
  intro i hi
  have hri := recOf_mem rA S i hi
  set Ls := (sitesL im (recOf rA i)).flatMap (siteEnt im SC SB) with hLs
  have hsub : (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i) ⊆ insert 0 Ls.toFinset := by
    intro j hj
    obtain ⟨_, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjT, s, hs1, hs2⟩ := Finset.mem_filter.1 hj
    rcases Finset.mem_insert.1 hjT with rfl | hjS
    · exact Finset.mem_insert_self _ _
    · have hjS' := List.mem_toFinset.1 hjS
      have hj0 : j ≠ 0 := (hS0 j hjS').ne'
      rw [recOf, if_neg hj0] at hs2
      obtain ⟨h0, hn⟩ := hsite _ hri s hs1
      exact Finset.mem_insert_of_mem
        (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨s, hs1, (hidx s h0 hn j).2 ⟨hjS', hs2⟩⟩))
  have hlen : Ls.length ≤ k * d := by
    rw [hLs, List.length_flatMap]
    have h1 : ∀ x ∈ (sitesL im (recOf rA i)).map (fun x => (siteEnt im SC SB x).length), x ≤ d := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h0, hn⟩ := hsite _ hri s hs
      rw [siteEnt_length]
      have := hcnt s h0 hn
      omega
    have h2 := List.sum_le_card_nsmul _ d h1
    rw [List.length_map, sitesL_length, smul_eq_mul] at h2
    have h3 : (im (recOf rA i)).toNat ≤ k := by have := hrecK _ hri; omega
    calc _ ≤ (im (recOf rA i)).toNat * d := h2
      _ ≤ k * d := Nat.mul_le_mul_right _ h3
  calc _ ≤ (insert 0 Ls.toFinset).card := Finset.card_le_card hsub
    _ ≤ Ls.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ Ls.length + 1 := by have := List.toFinset_card_le Ls; omega
    _ ≤ k * d + 1 := by omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma capOK_of_good {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {r : V}
    {m Δ : ℕ} (hdeg : ∀ i ∈ T, ((T.filter (adj i)).erase i).card ≤ Δ) {σ : St V}
    (hg : Good adj T r m σ) (hE : σ.E.Nodup) :
    σ.C.length ≤ m ∧ σ.F.length ≤ m * (Δ + 1) ∧ σ.E.length ≤ m * (Δ + 1) := by
  have hC := hg.len
  have hdegC : ∀ i ∈ σ.C.toFinset, ((T.filter (adj i)).erase i).card ≤ Δ := fun i hi => hdeg i (hg.sub hi)
  have hb := LindbladStructLearn.Gibbs.card_nbhd_le (adj := adj) Δ hdegC
  have hCc : σ.C.toFinset.card ≤ m := (List.toFinset_card_le _).trans hC
  have hFE := hg.bdry
  have hF : σ.F.length = σ.F.toFinset.card := (List.toFinset_card_of_nodup hg.nodupF).symm
  have hE' : σ.E.length = σ.E.toFinset.card := (List.toFinset_card_of_nodup hE).symm
  have hFs : σ.F.toFinset.card ≤ Δ * σ.C.toFinset.card := by
    rw [← hFE] at hb; exact (Finset.card_le_card Finset.subset_union_left).trans hb
  have hEs : σ.E.toFinset.card ≤ Δ * σ.C.toFinset.card := by
    rw [← hFE] at hb; exact (Finset.card_le_card Finset.subset_union_right).trans hb
  have hm : Δ * σ.C.toFinset.card ≤ m * (Δ + 1) := by nlinarith
  exact ⟨hC, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.recK (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ q ∈ rA :: S, 0 ≤ s0.intMem q ∧ s0.intMem q ≤ k := fun q hq => by
  obtain ⟨⟨h1, h2, -, -⟩, -⟩ := H.hrec q hq; exact ⟨h1, h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.deg (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ s0.intMem rA i)).erase i).card ≤ k * d + 1 :=
  deg_adjZ (n := n) s0.intMem k d rA SC SB S H.hS0 H.recK H.hsite H.hidx H.hcnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.cap (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) {σ : St ℤ}
    (h : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m σ ∧ PrS σ) : CapOK m (capB k d m) σ := by
  obtain ⟨c1, c2, c3⟩ := capOK_of_good H.deg h.1 h.2.2
  have e : m * (k * d + 1 + 1) = capB k d m := by unfold capB; ring
  rw [e] at c2 c3
  exact ⟨c1, c2, c3⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (s : MState) (rA SC SB NL : ℤ) (f : ℤ) (C F E : List ℤ) (Ls Ld cap : ℕ)
    (h700 : s.core.ptrs 700 = rA) (h701 : s.core.ptrs 701 = SC) (h702 : s.core.ptrs 702 = SB)
    (h708 : s.core.ptrs 708 = NL) (h720 : s.core.ptrs 720 = f) (h10 : s.core.ptrs 10 = 0)
    (h741 : s.core.ptrs 741 = C.length) (h743 : s.core.ptrs 743 = F.length) (h745 : s.core.ptrs 745 = E.length)
    (hC : ∀ i < C.length, s.intMem (s.core.ptrs 740 + i) = C[i]!)
    (hF : ∀ i < F.length, s.intMem (s.core.ptrs 742 + i) = F[i]!)
    (hE : ∀ i < E.length, s.intMem (s.core.ptrs 744 + i) = E[i]!)
    (hsz : 0 ≤ s.intMem (recOf rA f) ∧ s.intMem (recOf rA f) ≤ Ls)
    (hcnt : ∀ x ∈ sitesL s.intMem (recOf rA f), 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ Ld)
    (hcap : Ls * Ld ≤ cap)
    (hCo : ∀ i < C.length, Out NL cap (s.core.ptrs 740 + i))
    (hFo : ∀ i < F.length, Out NL cap (s.core.ptrs 742 + i))
    (hEo : ∀ i < E.length, Out NL cap (s.core.ptrs 744 + i))
    (hro : ∀ r : ℤ, 0 ≤ r → r ≤ Ls → Out NL cap (recOf rA f + r))
    (hio : ∀ x ∈ sitesL s.intMem (recOf rA f), Out NL cap (SC + x) ∧ Out NL cap (SB + x) ∧
        ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → Out NL cap (s.intMem (SB + x) + j)),
    Runs NEWL s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ NEWLp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ a, (a < NL ∨ NL + cap ≤ a) → u.intMem a = s.intMem a) ∧
      u.core.ptrs 716 = (newLm s.intMem rA SC SB C F E f).length ∧
      (newLm s.intMem rA SC SB C F E f).length ≤ Ls * Ld ∧
      ∀ i < (newLm s.intMem rA SC SB C F E f).length,
        u.intMem (NL + i) = (newLm s.intMem rA SC SB C F E f)[i]!)
      (Ls * (Ld * ((C.length + F.length + E.length + cap) * 9 + 24 + 2) + 9 + 2) + 12) :=
  @LindbladStructLearn.Mach.B.NEWL_run
end LindbladStructLearn.Mach.B
