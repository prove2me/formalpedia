-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.DFS_init
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:43.803159+00:00
-- url     : https://prove2.me/submissions/007fb7c3-fd48-416e-af02-11898f258bf4

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_98.hex_4b.Thm_LindbladStructLearn_Mach_B_NEWL_run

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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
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
lemma sitesL_congr (im im' : ℤ → ℤ) (q W : ℤ) (h : ∀ a, a < W → im a = im' a) (hq : q < W)
    (hr : ∀ r : ℕ, r < (im q).toNat → q + 1 + r < W) : sitesL im q = sitesL im' q := by
  rw [sitesL_eq, sitesL_eq, ← h q hq]
  refine List.map_congr_left fun r hr' => ?_
  exact h _ (hr r (List.mem_range.1 hr'))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RecBelow_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : RecBelow im' k q W := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have e := h q (by omega)
  exact ⟨by omega, by omega, h3, h4⟩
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
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable (C F E : List ℤ)
lemma foldl_gIns (L acc : List ℤ) (hacc : acc.Nodup) :
    (L.foldl (gIns C F E) acc).Nodup ∧
      ∀ x, x ∈ L.foldl (gIns C F E) acc ↔ x ∈ acc ∨ (x ∈ L ∧ ¬(x ∈ C ∨ x ∈ F ∨ x ∈ E)) := by
  induction L generalizing acc with
  | nil => simp [hacc]
  | cons a L ih =>
    simp only [List.foldl_cons]
    have h1 : (gIns C F E acc a).Nodup ∧
        ∀ x, x ∈ gIns C F E acc a ↔ x ∈ acc ∨ (x = a ∧ ¬(x ∈ C ∨ x ∈ F ∨ x ∈ E)) := by
      unfold gIns
      split_ifs with h
      · refine ⟨hacc, fun x => ⟨fun hx => Or.inl hx, ?_⟩⟩
        rintro (hx | ⟨rfl, hx⟩)
        · exact hx
        · rcases h with h | h | h | h
          · exact absurd (Or.inl h) hx
          · exact absurd (Or.inr (Or.inl h)) hx
          · exact absurd (Or.inr (Or.inr h)) hx
          · exact h
      · push_neg at h
        refine ⟨List.nodup_append.2 ⟨hacc, List.nodup_singleton a, ?_⟩, fun x => ?_⟩
        · intro x hx y hy; rw [List.mem_singleton] at hy; rintro rfl; exact h.2.2.2 (hy ▸ hx)
        · simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (hx | rfl)
            · exact Or.inl hx
            · exact Or.inr ⟨rfl, by tauto⟩
          · rintro (hx | ⟨rfl, -⟩)
            · exact Or.inl hx
            · exact Or.inr rfl
    obtain ⟨i1, i2⟩ := ih _ h1.1
    refine ⟨i1, fun x => ?_⟩
    rw [i2, h1.2]
    simp only [List.mem_cons]
    tauto
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable (C F E : List ℤ)
lemma foldl_gIns2 (im : ℤ → ℤ) (SC SB : ℤ) (sites acc : List ℤ) (hacc : acc.Nodup) :
    (sites.foldl (fun acc s => (Mach.B.siteEnt im SC SB s).foldl (gIns C F E) acc) acc).Nodup ∧
      ∀ x, x ∈ sites.foldl (fun acc s => (Mach.B.siteEnt im SC SB s).foldl (gIns C F E) acc) acc ↔
        x ∈ acc ∨ ((∃ s ∈ sites, x ∈ Mach.B.siteEnt im SC SB s) ∧ ¬(x ∈ C ∨ x ∈ F ∨ x ∈ E)) := by
  induction sites generalizing acc with
  | nil => simp [hacc]
  | cons a L ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_gIns C F E (Mach.B.siteEnt im SC SB a) acc hacc
    obtain ⟨i1, i2⟩ := ih _ h1
    refine ⟨i1, fun x => ?_⟩
    rw [i2, h2]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma newLm_eq (im : ℤ → ℤ) (rA SC SB : ℤ) (C F E : List ℤ) (f : ℤ) :
    Mach.B.newLm im rA SC SB C F E f =
      (Mach.B.sitesL im (Mach.B.recOf rA f)).foldl
        (fun acc s => (Mach.B.siteEnt im SC SB s).foldl (gIns C F E) acc) [] := rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem newLm_adm {n : ℕ} (im : ℤ → ℤ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ Mach.B.siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ Mach.B.sitesL im t)
    (σ : St ℤ) (h0 : (0 : ℤ) ∈ σ.C) (f : ℤ) (hf : f ∈ insert 0 S.toFinset) :
    Adm (adjZ im rA) (insert 0 S.toFinset) σ f (Mach.B.newLm im rA SC SB σ.C σ.F σ.E f) := by
  obtain ⟨hnd, hmem⟩ := foldl_gIns2 σ.C σ.F σ.E im SC SB (Mach.B.sitesL im (Mach.B.recOf rA f)) [] List.nodup_nil
  rw [← newLm_eq] at hnd hmem
  have hrec : Mach.B.recOf rA f ∈ rA :: S := by
    unfold Mach.B.recOf
    split_ifs with h
    · exact List.mem_cons_self
    · rcases Finset.mem_insert.1 hf with h' | h'
      · exact absurd h' h
      · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
  refine ⟨hnd, ?_⟩
  ext x
  rw [List.mem_toFinset, hmem]
  simp only [List.not_mem_nil, false_or, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨⟨s, hs, hx⟩, hn⟩
    obtain ⟨hs0, hsn⟩ := hsite _ hrec s hs
    obtain ⟨hxS, hsx⟩ := (hidx s hs0 hsn x).1 hx
    have hx0 : x ≠ 0 := (hS0 x hxS).ne'
    refine ⟨⟨Or.inr hxS, s, hs, ?_⟩, by tauto⟩
    unfold Mach.B.recOf; rw [if_neg hx0]; exact hsx
  · rintro ⟨⟨hxT, s, hs, hsx⟩, hn⟩
    have hxS : x ∈ S := by
      rcases hxT with rfl | h
      · exact absurd (Or.inl (Or.inl h0)) hn
      · exact h
    have hx0 : x ≠ 0 := (hS0 x hxS).ne'
    unfold Mach.B.recOf at hsx; rw [if_neg hx0] at hsx
    obtain ⟨hs0, hsn⟩ := hsite _ hrec s hs
    exact ⟨⟨s, hs, (hidx s hs0 hsn x).2 ⟨hxS, hsx⟩⟩, by tauto⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem L0_spec {n : ℕ} (im : ℤ → ℤ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ Mach.B.siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ Mach.B.sitesL im t) :
    (Mach.B.newLm im rA SC SB [0] [] [] 0).Nodup ∧
      (Mach.B.newLm im rA SC SB [0] [] [] 0).toFinset =
        ((insert 0 S.toFinset).filter (adjZ im rA 0)).erase 0 := by
  have h := newLm_adm (n := n) im rA SC SB S hS0 hsite hidx ⟨[0], [], []⟩ (by simp) 0 (Finset.mem_insert_self _ _)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ext x; simp [and_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCPb_noLoop : GCPb.NoLoop := by simp [GCPb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCPb_steps (y : MState) : GCPb.steps y ≤ 5 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [GCPb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCPb_fin (y : MState) :
    let u := GCPb.fin y
    u.intMem = Function.update y.intMem (y.core.ptrs 718) (y.intMem (y.core.ptrs 717)) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 717 → q ≠ 718 → q ≠ 719 → q ≠ 739 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 717 + 1 ∧ u.core.ptrs 718 = y.core.ptrs 718 + 1 ∧
    u.core.ptrs 719 = y.core.ptrs 719 + 1 := by
  intro u
  have E : u = GCPb.fin y := rfl
  simp only [GCPb, sq, Stmt2.fin, ild, ist, pin] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨?_, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩
  · funext a; simp [Function.update_apply]
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma GCP_run (t : MState) (c cnt : ℕ) (src dst : ℤ) (hc : t.core.ptrs c = cnt) (hcne : c ∉ GCPp)
    (h717 : t.core.ptrs 717 = src) (h718 : t.core.ptrs 718 = dst) (hok : dst ≤ src ∨ src + cnt ≤ dst) :
    Runs (GCP c) t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
      u.durations = t.durations ∧ (∀ q, q ∉ GCPp → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 717 = src + cnt ∧ u.core.ptrs 718 = dst + cnt ∧
      ∀ a, u.intMem a = if dst ≤ a ∧ a < dst + cnt then t.intMem (src + (a - dst)) else t.intMem a)
      (cnt * 7 + 2) := by
  simp only [GCPp, Finset.mem_insert, Finset.mem_singleton, not_or] at hcne
  obtain ⟨c1, c2, c3, c4⟩ := hcne
  refine Runs.ins_le (i := .core (.pset 719 0)) trivial ?_ (c := cnt * (5 + 2) + 1) (by omega)
  set t0 := ains (.core (.pset 719 0)) t with ht0
  let Inv : ℕ → MState → Prop := fun i u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ∉ GCPp → u.core.ptrs q = t.core.ptrs q) ∧ u.core.ptrs 719 = i ∧
    u.core.ptrs 717 = src + i ∧ u.core.ptrs 718 = dst + i ∧
    ∀ a, u.intMem a = if dst ≤ a ∧ a < dst + i then t.intMem (src + (a - dst)) else t.intMem a
  have hpq : ∀ q, q ∉ GCPp → t0.core.ptrs q = t.core.ptrs q := by
    intro q hq; simp only [GCPp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [ht0, ains, Function.update_apply, hq.2.2.1]
  have h0 : Inv 0 t0 := ⟨by simp [ht0, ains], by simp [ht0, ains], by simp [ht0, ains], by simp [ht0, ains],
    hpq, by simp [ht0, ains], by simp [ht0, ains, h717], by simp [ht0, ains, h718],
    fun a => by simp [ht0, ains]⟩
  have hGc : ∀ q, q ∉ GCPp → q = c ∨ True := fun _ _ => Or.inr trivial
  refine (Runs.forLoop (x := c) (y := 719) (b := GCPb) Inv cnt 5 (fun i u hu => ⟨?_, hu.2.2.2.2.2.1⟩)
    (fun i hi u hu => ?_) t0 h0).mono (fun u hu => ?_) le_rfl
  · rw [hu.2.2.2.2.1 c (by simp [GCPp, c1, c2, c3, c4]), hc]
  · obtain ⟨um, ur, uo, ud, up, u719, u717, u718, ui⟩ := hu
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := GCPb_fin (tick u)
    refine Runs.of_fin GCPb_noLoop ?_ (GCPb_steps _)
    refine ⟨by rw [tick_mem, e2, tick_mem, um], by rw [tick_regs, e3, tick_regs, ur],
      by rw [tick_output, e4, tick_output, uo], by rw [tick_durations, e5, tick_durations, ud],
      fun q hq => ?_, by rw [tick_ptrs, e9, tick_ptrs, u719]; push_cast; ring,
      by rw [tick_ptrs, e7, tick_ptrs, u717]; push_cast; ring,
      by rw [tick_ptrs, e8, tick_ptrs, u718]; push_cast; ring, fun a => ?_⟩
    · have hq' := hq; simp only [GCPp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      rw [tick_ptrs, e6 q hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2, tick_ptrs, up q hq]
    · rw [tick_intMem, e1]
      simp only [tick_ptrs, tick_intMem, u717, u718, Function.update_apply, ui]
      have hrd : ¬ (dst ≤ src + i ∧ src + i < dst + i) := by omega
      rw [if_neg hrd]
      by_cases ha : a = dst + i
      · rw [if_pos ha, if_pos (by push_cast; omega)]; congr 1; omega
      · rw [if_neg ha]
        by_cases h1 : dst ≤ a ∧ a < dst + i
        · rw [if_pos h1, if_pos (by push_cast; omega)]
        · rw [if_neg h1, if_neg (by push_cast; omega)]
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, u717, u718, ui⟩, rfl⟩ := hu
    exact ⟨um, ur, uo, ud, fun q hq => by rw [tick_ptrs, up q hq], by rw [tick_ptrs, u717],
      by rw [tick_ptrs, u718], fun a => by rw [tick_intMem, ui]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma sitesL_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : Mach.B.RecBelow im k q W) : Mach.B.sitesL im q = Mach.B.sitesL im' q := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [Mach.B.sitesL_eq, Mach.B.sitesL_eq, ← h q (by omega)]
  refine List.map_congr_left fun r hr => ?_
  have := List.mem_range.1 hr
  exact h _ (by omega)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_append {Q R : MState → Prop} {c1 c2 : ℕ} :
    ∀ (l1 l2 : List Stmt2) (s : MState), l1 ≠ [] → l2 ≠ [] → Runs (sq l1) s R c1 →
      (∀ s', R s' → Runs (sq l2) s' Q c2) → Runs (sq (l1 ++ l2)) s Q (c1 + c2) := by
  intro l1
  induction l1 generalizing c1 with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a t ih =>
    intro l2 s _ h2 ha hb
    cases t with
    | nil =>
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact Runs.seq ha hb
    | cons b t' =>
      obtain ⟨s', m, he, hm, hR⟩ := ha
      cases he with
      | seq he1 he2 =>
        rename_i s1 m1 m2
        obtain ⟨s'', m', he', hm', hQ⟩ := ih (c1 := m2) l2 s1 (List.cons_ne_nil _ _) h2 ⟨s', m2, he2, le_rfl, hR⟩ hb
        exact ⟨s'', m1 + m', Exec2.seq he1 he', by omega, hQ⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma n700 : (700 : ℕ) ∉ LEAFr := by
  simp [LEAFr, MOBr, TMRegs, mainRegs, qRegs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma n701 : (701 : ℕ) ∉ LEAFr := by
  simp [LEAFr, MOBr, TMRegs, mainRegs, qRegs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_congrW {im im' : ℤ → ℤ} {W SC SB x : ℤ} (h : ∀ a < W, im a = im' a) (h1 : SC + x < W)
    (h2 : SB + x < W) (h3 : ∀ j : ℤ, 0 ≤ j → j < im (SC + x) → im (SB + x) + j < W) :
    siteEnt im SC SB x = siteEnt im' SC SB x :=
  siteEnt_congr im im' SC SB x (h _ h1) (h _ h2) (fun j hj0 hj1 => h _ (h3 j hj0 hj1))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma newLm_congr {im im' : ℤ → ℤ} {W : ℤ} (h : ∀ a < W, im a = im' a) (k : ℕ) (rA SC SB : ℤ)
    (C F E : List ℤ) (f : ℤ) (hq : RecBelow im k (recOf rA f) W)
    (hx : ∀ x ∈ sitesL im (recOf rA f), SC + x < W ∧ SB + x < W ∧
      ∀ j : ℤ, 0 ≤ j → j < im (SC + x) → im (SB + x) + j < W) :
    newLm im rA SC SB C F E f = newLm im' rA SC SB C F E f := by
  unfold newLm
  rw [← LindbladStructLearn.Gibbs.sitesL_congr h hq]
  apply List.foldl_ext
  intro acc x hx'
  rw [siteEnt_congrW h (hx x hx').1 (hx x hx').2.1 (hx x hx').2.2]
end LindbladStructLearn.Mach.B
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
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSr {q : ℕ} (h : q ∉ DFSr) : q ∉ LEAFr ∧ q ≠ 700 ∧ q ≠ 701 := by
  simp only [DFSr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma StackAt_one {im : ℤ → ℤ} {STK : ℤ} {m B : ℕ} {σ : St ℤ}
    (h : FrameAt im STK (3 + m) (3 + m + B) σ) : StackAt im STK m B [σ] := by
  intro i hi
  match i, hi with
  | 0, _ => simpa using h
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
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN1_noLoop : (sq IN1).NoLoop := by simp [IN1, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN1_steps (y : MState) : (sq IN1).steps y ≤ 22 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IN1, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN1_fin (y : MState) :
    let u := (sq IN1).fin y
    let S0 := y.core.ptrs 705
    u.intMem = Function.update (Function.update (Function.update (Function.update y.intMem S0 1)
      (S0 + 1) 0) (S0 + 1 + 1) 0) (S0 + 1 + 1 + 1) 0 ∧
    u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 700 → q ≠ 701 → u.core.regs q = y.core.regs q) ∧ u.core.regs 700 = 0 ∧ u.core.regs 701 = 0 ∧
    (∀ q, q ≠ 710 → q ≠ 737 → q ≠ 738 → q ≠ 740 → q ≠ 741 → q ≠ 742 → q ≠ 743 → q ≠ 744 → q ≠ 745 →
      q ≠ 720 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 710 = S0 ∧ u.core.ptrs 740 = S0 + 1 + 1 + 1 ∧ u.core.ptrs 741 = 1 ∧ u.core.ptrs 743 = 0 ∧
    u.core.ptrs 745 = 0 ∧ u.core.ptrs 742 = S0 + y.core.ptrs 712 ∧ u.core.ptrs 744 = S0 + y.core.ptrs 713 ∧
    u.core.ptrs 720 = 0 := by
  intro u S0
  have E : u = (sq IN1).fin y := rfl
  simp only [IN1, sq, Stmt2.fin, rcn, pcp, ps, ist, pin, pad] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨?_, rfl, rfl, rfl, fun q a b => ?_, ?_, ?_, fun q a b c d e f g h i j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try simp [Function.update_apply, *])
  all_goals (try rfl)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN2_noLoop : (sq IN2).NoLoop := by simp [IN2, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN2_steps (y : MState) : (sq IN2).steps y ≤ 2 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IN2, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN2_fin (y : MState) :
    let u := (sq IN2).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 717 → q ≠ 718 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 717 = y.core.ptrs 708 ∧ u.core.ptrs 718 = y.core.ptrs 742 := by
  intro u
  have E : u = (sq IN2).fin y := rfl
  simp only [IN2, sq, Stmt2.fin, pcp] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b => ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN3_noLoop : (sq IN3).NoLoop := by simp [IN3, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN3_steps (y : MState) : (sq IN3).steps y ≤ 5 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [IN3, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IN3_fin (y : MState) :
    let u := (sq IN3).fin y
    u.intMem = Function.update y.intMem (y.core.ptrs 710 + 1) (y.core.ptrs 716) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 709 → q ≠ 710 → q ≠ 738 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 709 = 1 ∧ u.core.ptrs 710 = y.core.ptrs 710 + y.core.ptrs 704 := by
  intro u
  have E : u = (sq IN3).fin y := rfl
  simp only [IN3, sq, Stmt2.fin, pcp, pin, ist, ps, pad] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c => ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INIT_mem (m B kd : ℕ) (STK NLb LCb : ℤ) (L0 : List ℤ) (y0 M1 M2 M4 M5 : ℤ → ℤ) (hm : 1 ≤ m)
    (hNL : NLb + kd ≤ STK) (hLN : LCb ≤ NLb) (hlen : L0.length ≤ kd)
    (hM1 : M1 = Function.update (Function.update (Function.update (Function.update y0 STK 1)
      (STK + 1) 0) (STK + 1 + 1) 0) (STK + 1 + 1 + 1) 0)
    (hM2o : ∀ a, (a < NLb ∨ NLb + (kd : ℤ) ≤ a) → M2 a = M1 a)
    (hM2L : ∀ i < L0.length, M2 (NLb + i) = L0[i]!)
    (hM4 : ∀ a, M4 a = if STK + (3 + m) ≤ a ∧ a < STK + (3 + m) + L0.length then
      M2 (NLb + (a - (STK + (3 + m)))) else M2 a)
    (hM5 : M5 = Function.update M4 (STK + 1) L0.length) :
    (∀ a < LCb, M5 a = y0 a) ∧ FrameAt M5 STK (3 + m) (3 + m + B) (st0 0 L0) := by
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hkd : (0 : ℤ) ≤ kd := by positivity
  have hl : (L0.length : ℤ) ≤ kd := by exact_mod_cast hlen
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM5, Function.update_of_ne (by omega), hM4, if_neg (by omega), hM2o a (Or.inl (by omega)), hM1,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · rw [hM5, Function.update_of_ne (by omega), hM4, if_neg (by omega), hM2o _ (Or.inr (by omega)), hM1,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
    simp [st0]
  · rw [hM5, Function.update_self]; simp [st0]
  · rw [hM5, Function.update_of_ne (by omega), hM4, if_neg (by omega), hM2o _ (Or.inr (by omega)), hM1]
    simp only [Function.update_apply]
    split_ifs <;> first | omega | simp [st0]
  · intro i hi
    simp only [st0, List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    rw [hM5, Function.update_of_ne (by push_cast; omega), hM4, if_neg (by push_cast; omega),
      hM2o _ (Or.inr (by push_cast; omega)), hM1, show STK + 3 + ((0 : ℕ) : ℤ) = STK + 1 + 1 + 1 by push_cast; ring,
      Function.update_self]
    simp [st0]
  · intro i hi
    simp only [st0] at hi ⊢
    rw [hM5, Function.update_of_ne (by omega), hM4, if_pos (by omega)]
    rw [show NLb + (STK + (3 + (m : ℤ)) + (i : ℤ) - (STK + (3 + m))) = NLb + i by ring, hM2L i hi]
  · intro i hi
    simp [st0] at hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INITp_sub : ∀ q, q ∉ DFSp → q ∉ NEWLp ∧ q ∉ GCPp ∧ q ≠ 709 ∧ q ≠ 710 ∧ q ≠ 720 ∧ q ≠ 737 ∧ q ≠ 738 ∧
    q ≠ 740 ∧ q ≠ 741 ∧ q ≠ 742 ∧ q ≠ 743 ∧ q ≠ 744 ∧ q ≠ 745 ∧ q ≠ 717 ∧ q ≠ 718 := by
  intro q hq
  have h1 : q ∉ NEWLp := fun h => hq (by simp only [DFSp, Finset.mem_union]; exact Or.inl (Or.inr h))
  have h3 : q ∉ ({502, 600, 601, 602, 603, 709, 710, 715, 717, 718, 719, 720, 736, 737, 738,
      739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749} : Finset ℕ) := fun h => hq (Finset.mem_union_right _ h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  have h2 : q ∉ GCPp := fun h => by simp only [GCPp, Finset.mem_insert, Finset.mem_singleton] at h; omega
  exact ⟨h1, h2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem DFS_init {s : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s n k d m rA SC SB LCb NLb W STK β S) :
    Runs (sq (IN1 ++ ([NEWL] ++ (IN2 ++ ([GCP 716] ++ IN3))))) s
      (fun u => MInv s k d m LCb W STK [st0 0 (newLm s.intMem rA SC SB [0] [] [] 0)] 0 u)
      (NEWLc k d m + 14 * frameS k d m + 100) := by
  set L0 := newLm s.intMem rA SC SB [0] [] [] 0 with hL0
  have hm1 := H.hm
  have hWS := H.hWS
  have hLN := H.hLN
  have hNW := H.hNW
  have h36 := H.h36
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  have hLi : (0 : ℤ) ≤ LEAFi k m := by positivity
  have hr0 : recOf rA 0 = rA := by simp [recOf]
  obtain ⟨⟨r1, r2, r3, r4⟩, r5⟩ := H.hrec _ List.mem_cons_self
  
  obtain ⟨e1i, e1m, e1o, e1d, e1r, e1700, e1701, e1p, e1710, e1740, e1741, e1743, e1745, e1742, e1744, e1720⟩ :=
    IN1_fin s
  set z1 := (sq IN1).fin s with hz1
  rw [H.h705] at e1i e1710 e1740 e1742 e1744
  rw [H.h712] at e1742
  rw [H.h713] at e1744
  have z1lo : ∀ a, a < STK → z1.intMem a = s.intMem a := fun a ha => by
    rw [e1i, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hp1 : ∀ q, q < 700 ∨ (700 ≤ q ∧ q < 709) → z1.core.ptrs q = s.core.ptrs q := fun q hq =>
    e1p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hRy : RecBelow z1.intMem k (recOf rA 0) LCb := by
    rw [hr0]; exact RecBelow_congr (fun a ha => (z1lo a (by omega)).symm) (H.hrec _ List.mem_cons_self).1
  have hsitesy : sitesL z1.intMem (recOf rA 0) = sitesL s.intMem (recOf rA 0) :=
    LindbladStructLearn.Gibbs.sitesL_congr (fun a ha => z1lo a (by omega)) hRy
  have hx : ∀ x ∈ sitesL z1.intMem (recOf rA 0), SC + x < LCb ∧ SB + x < LCb ∧
      ∀ j : ℤ, 0 ≤ j → j < z1.intMem (SC + x) → z1.intMem (SB + x) + j < LCb := by
    intro x hx
    rw [hsitesy, hr0] at hx
    obtain ⟨x0, xn⟩ := H.hsite _ List.mem_cons_self x hx
    obtain ⟨b1, b2, -, b4⟩ := H.hidxB x x0 xn
    refine ⟨b1, b2, fun j hj0 hj1 => ?_⟩
    rw [z1lo _ (by omega)] at hj1
    rw [z1lo _ (by omega)]
    exact b4 j hj0 hj1
  have eL : newLm z1.intMem rA SC SB [0] [] [] 0 = L0 :=
    newLm_congr (fun a ha => z1lo a (by omega)) k rA SC SB [0] [] [] 0 hRy hx
  refine Runs.mono (c := 22 + ((k * (d * ((([0] : List ℤ).length + ([] : List ℤ).length + ([] : List ℤ).length
    + k * d) * 9 + 24 + 2) + 9 + 2) + 12) + (2 + ((L0.length * 7 + 2) + 5)))) ?_ (fun _ h => h) ?_
  swap
  · have hlen : L0.length ≤ k * d + 1 := by
      obtain ⟨hnd, hfs⟩ := LindbladStructLearn.Gibbs.L0_spec (n := n) s.intMem rA SC SB S H.hS0 H.hsite H.hidx
      rw [← List.toFinset_card_of_nodup hnd, hfs]
      exact H.deg 0 (Finset.mem_insert_self _ _)
    have hkdB : k * d + 2 ≤ capB k d m := by unfold capB; nlinarith
    have h1 : d * ((([0] : List ℤ).length + ([] : List ℤ).length + ([] : List ℤ).length + k * d) * 9 + 24 + 2) ≤
        d * ((m + 2 * capB k d m + k * d) * 9 + 30) :=
      Nat.mul_le_mul_left _ (by simp only [List.length_cons, List.length_nil]; omega)
    have h2 : k * (d * ((([0] : List ℤ).length + ([] : List ℤ).length + ([] : List ℤ).length + k * d) * 9 + 24 + 2)
        + 9 + 2) ≤ k * (d * ((m + 2 * capB k d m + k * d) * 9 + 30) + 12) := Nat.mul_le_mul_left _ (by omega)
    unfold NEWLc frameS
    omega
  refine Runs.sq_append IN1 _ s (by simp [IN1]) (by simp)
    (Runs.of_fin IN1_noLoop (Q := fun u => u = z1) rfl (IN1_steps s)) (fun u1 hu1 => ?_)
  subst hu1
  
  have hN := NEWL_run z1 rA SC SB NLb 0 [0] [] [] k d (k * d)
    (by rw [hp1 700 (by omega), H.h700]) (by rw [hp1 701 (by omega), H.h701]) (by rw [hp1 702 (by omega), H.h702])
    (by rw [hp1 708 (by omega), H.h708]) (by rw [e1720] <;> rfl) (by rw [hp1 10 (by omega), H.h10])
    (by rw [e1741] <;> rfl) (by rw [e1743] <;> rfl) (by rw [e1745] <;> rfl)
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      rw [e1740, e1i]; simp)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi)
    (by rw [z1lo _ (by omega), hr0]; exact ⟨r1, r2⟩)
    (fun x hx' => by
      rw [hsitesy, hr0] at hx'
      obtain ⟨x0, xn⟩ := H.hsite _ List.mem_cons_self x hx'
      rw [z1lo _ (by have := (H.hidxB x x0 xn).1; omega)]
      exact H.hcnt x x0 xn)
    le_rfl
    (fun i _ => Or.inr (by rw [e1740]; push_cast; omega))
    (fun i hi => by simp at hi) (fun i hi => by simp at hi)
    (fun r h0 h1 => Or.inl (by rw [hr0]; omega))
    (fun x hx' => by
      obtain ⟨b1, b2, b4⟩ := hx x hx'
      exact ⟨Or.inl (by omega), Or.inl (by omega), fun j h0 h1 => Or.inl (by have := b4 j h0 h1; omega)⟩)
  rw [eL] at hN
  refine Runs.sq_append [NEWL] _ z1 (by simp) (by simp) hN (fun z2 hz2 => ?_)
  obtain ⟨z2m, z2r, z2o, z2d, z2p, z2i, z2716, hlenL, hgetL⟩ := hz2
  have hNL' : NLb + (k * d : ℕ) ≤ STK := by push_cast; omega
  
  refine Runs.sq_append IN2 _ z2 (by simp [IN2]) (by simp)
    (Runs.of_fin IN2_noLoop (Q := fun u => u = (sq IN2).fin z2) rfl (IN2_steps z2)) (fun z3 hz3 => ?_)
  obtain ⟨e3i, e3m, e3r, e3o, e3d, e3p, e3717, e3718⟩ := IN2_fin z2
  rw [← hz3] at e3i e3m e3r e3o e3d e3p e3717 e3718
  rw [z2p 708 (by simp [NEWLp]), hp1 708 (by omega), H.h708] at e3717
  rw [z2p 742 (by simp [NEWLp]), e1742] at e3718
  have z3716 : z3.core.ptrs 716 = L0.length := by rw [e3p 716 (by decide) (by decide), z2716]
  
  refine Runs.sq_append [GCP 716] _ z3 (by simp) (by simp [IN3])
    (GCP_run z3 716 L0.length NLb (STK + (3 + m)) z3716 (by simp [GCPp]) e3717 e3718
      (Or.inr (by have : (L0.length : ℤ) ≤ k * d := by exact_mod_cast hlenL
                  push_cast at hNL'; omega))) (fun z4 hz4 => ?_)
  obtain ⟨z4m, z4r, z4o, z4d, z4p, -, -, z4i⟩ := hz4
  have z4710 : z4.core.ptrs 710 = STK := by
    rw [z4p 710 (by simp [GCPp]), e3p 710 (by decide) (by decide), z2p 710 (by simp [NEWLp]), e1710]
  have z4716 : z4.core.ptrs 716 = L0.length := by rw [z4p 716 (by simp [GCPp]), z3716]
  have z4704 : z4.core.ptrs 704 = frameS k d m := by
    rw [z4p 704 (by simp [GCPp]), e3p 704 (by decide) (by decide), z2p 704 (by simp [NEWLp]), hp1 704 (by omega),
      H.h704]
  
  refine Runs.of_fin IN3_noLoop ?_ (IN3_steps z4)
  obtain ⟨e5i, e5m, e5r, e5o, e5d, e5p, e5709, e5710⟩ := IN3_fin z4
  rw [z4710, z4716] at e5i
  rw [z4710, z4704] at e5710
  have hI := INIT_mem m (capB k d m) (k * d) STK NLb LCb L0 s.intMem z1.intMem z3.intMem z4.intMem
    ((sq IN3).fin z4).intMem hm1 hNL' (by omega) (by omega) e1i (fun a ha => by rw [e3i]; exact z2i a ha)
    (fun i hi => by rw [e3i]; exact hgetL i hi) z4i e5i
  refine ⟨by rw [e5o, z4o, e3o, z2o, e1o], by rw [e5d, z4d, e3d, z2d, e1d], fun q hq => ?_, fun q hq => ?_,
    hI.1, fun a ha => by rw [e5m, z4m, e3m, z2m, e1m], by rw [e5709]; simp, ?_, StackAt_one hI.2, ?_⟩
  · obtain ⟨n1, n2, n709, n710, n720, n737, n738, n740, n741, n742, n743, n744, n745, n717, n718⟩ :=
      INITp_sub q hq
    rw [e5p q n709 n710 n738, z4p q n2, e3p q n717 n718, z2p q n1,
      e1p q n710 n737 n738 n740 n741 n742 n743 n744 n745 n720]
  · obtain ⟨-, n700, n701⟩ := notDFSr hq
    rw [e5r, z4r, e3r, z2r, e1r q n700 n701]
  · rw [e5710]; simp [frameS]
  · rw [e5r, z4r, e3r, z2r, e1700, e1701]
    exact Complex.ext (by simp [cpx]) (by simp [cpx])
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
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
theorem _root_.solution :
    ∀ {s : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s n k d m rA SC SB LCb NLb W STK β S),
    Runs (sq (IN1 ++ ([NEWL] ++ (IN2 ++ ([GCP 716] ++ IN3))))) s
      (fun u => MInv s k d m LCb W STK [st0 0 (newLm s.intMem rA SC SB [0] [] [] 0)] 0 u)
      (NEWLc k d m + 14 * frameS k d m + 100) :=
  @LindbladStructLearn.Mach.B.DFS_init
end LindbladStructLearn.Mach.B
