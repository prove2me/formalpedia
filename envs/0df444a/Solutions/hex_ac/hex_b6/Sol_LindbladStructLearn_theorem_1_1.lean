-- Prove2me | solution 1 for LindbladStructLearn.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:02:04.065562+00:00
-- url     : https://prove2.me/submissions/5d884a4c-3ab1-4f4f-9dee-abe13d2376ac

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_c4.hex_4a.Thm_LindbladStructLearn_Mach_M11_prob_main11
import Theorems.hex_83.hex_06.Thm_LindbladStructLearn_Mach_M11_reach_main11
import Theorems.hex_57.hex_fc.Thm_LindbladStructLearn_Mach_M11_reach_zero11
import Theorems.hex_79.hex_dd.Thm_LindbladStructLearn_Mach_M11_cost11
import Theorems.hex_59.hex_fc.Thm_LindbladStructLearn_Mach_M11_admissible_prog11
import Theorems.hex_6d.hex_e8.Thm_LindbladStructLearn_Mach_M11_dur11
import Theorems.hex_5c.hex_56.Thm_LindbladStructLearn_CPT_evolution_isChannel

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_succ (N : ℕ) (s : MState) (E : MState → Prop) :
    mass P n evo (N + 1) s E = ((branches P n evo s).map fun b => b.1 * mass P n evo N b.2 E).sum :=
  rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_succ (N : ℕ) (s s' : MState) :
    Reach P n evo (N + 1) s s' ↔ ∃ b ∈ branches P n evo s, b.1 ≠ 0 ∧ Reach P n evo N b.2 s' :=
  Iff.rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma mass_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) s E = mass P n evo N s' E := by
  rw [mass_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma mass_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N (f^[m] s) E := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact mass_det (h m (by omega)) N E
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_det (P : Program) (s : MState) (ins : Instr) (hpc : P[s.core.pc]? = some ins)
    (hdet : IsDet ins) (hout : s.output = none) :
    branches P n evo s = [(1, dstep P s)] := by
  unfold branches dstep
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.single {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins)
    (hout : s.output = none) : DetRun P 1 s (dstep P s) :=
  ⟨fun i hi => by
    have : i = 0 := by omega
    subst this; exact ⟨hout, ins, hpc, hdet⟩, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.mass {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N s' E := by
  rw [← h.2]
  apply mass_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma sum_tens (F : Fin n → Bool → Op Bool) :
    ∑ w : Qubits n, tens (fun i => F i (w i)) = tens (fun i => ∑ b, F i b) := by
  ext x y
  simp only [tens, Matrix.sum_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma eigenProj_eq (A : Pauli n) (v : Qubits n) :
    eigenProj A v = tens (fun i => oneEigenProj (A i) (v i)) := rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma one_eigen_sum (a : Fin 4) :
    ∑ b : Bool, oneEigenProj a b = 1 := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [oneEigenProj, onePauli, Fintype.sum_bool] <;> norm_num
end LindbladStructLearn.AAux
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma oneEigenProj_trace (a : Fin 4) (b : Bool) : (oneEigenProj a b).trace = 1 := by
  fin_cases a <;> cases b <;>
    simp [oneEigenProj, onePauli, Matrix.trace] <;> norm_num
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma eigenProj_trace (A : Pauli n) (v : Qubits n) : (eigenProj A v).trace = 1 := by
  rw [eigenProj_eq, tens_trace]
  simp [oneEigenProj_trace]
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma eigenProj_sum (B : Pauli n) : ∑ w : Qubits n, eigenProj B w = 1 := by
  simp_rw [eigenProj_eq]
  rw [sum_tens (fun i b => oneEigenProj (B i) b)]
  simp_rw [one_eigen_sum]
  ext x y
  simp only [tens, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
theorem bornAmp_sum (Φ : Super (Qubits n) (Qubits n)) (hΦ : IsChannel Φ) (A : Pauli n)
    (v : Qubits n) (B : Pauli n) : ∑ w : Qubits n, bornAmp Φ A v B w = 1 := by
  simp only [bornAmp]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, eigenProj_sum, Matrix.one_mul, hΦ.2,
    eigenProj_trace]
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma bornAmp_re_sum (Φ : Super (Qubits n) (Qubits n)) (hΦ : IsChannel Φ) (A : Pauli n)
    (v : Qubits n) (B : Pauli n) : ∑ w : Qubits n, (bornAmp Φ A v B w).re = 1 := by
  rw [← Complex.re_sum, bornAmp_sum Φ hΦ, Complex.one_re]
end LindbladStructLearn
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_add (b : ℕ) : ∀ (a : ℕ) (s x : MState),
    Reach P n evo (a + b) s x ↔ ∃ y, Reach P n evo a s y ∧ Reach P n evo b y x := by
  intro a
  induction a with
  | zero => intro s x; simp only [zero_add, Reach]; exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨y, hy, h⟩ => hy ▸ h⟩
  | succ a ih =>
    intro s x
    rw [show a + 1 + b = (a + b) + 1 by ring, reach_succ]
    constructor
    · rintro ⟨br, hbr, h0, hr⟩
      obtain ⟨y, h1, h2⟩ := (ih br.2 x).mp hr
      exact ⟨y, by rw [reach_succ]; exact ⟨br, hbr, h0, h1⟩, h2⟩
    · rintro ⟨y, h1, h2⟩
      rw [reach_succ] at h1
      obtain ⟨br, hbr, h0, hr⟩ := h1
      exact ⟨br, hbr, h0, (ih br.2 x).mpr ⟨y, hr, h2⟩⟩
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
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma prm_teta (k n T : ℕ) (t η δ : ℝ) : (prmOf k n T t η δ).teta = t * η := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_prefix (s : MState) : ∀ b ∈ branches P n evo s, s.durations <+: b.2.durations := by
  intro b hb
  unfold branches at hb
  split_ifs at hb with h1
  · simp at hb; rw [hb]
  · revert hb
    rcases hP : P[s.core.pc]? with _ | ins
    · simp; intro hb; rw [hb]
    · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rcases hb with hb | hb <;> rw [hb]
      · split_ifs
        · intro hb; simp at hb; rw [hb]
        · intro hb; simp only [List.mem_map] at hb
          obtain ⟨w, _, rfl⟩ := hb
          exact List.prefix_append _ _
      · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_prefix : ∀ (m : ℕ) (s x : MState), Reach P n evo m s x → s.durations <+: x.durations := by
  intro m
  induction m with
  | zero => intro s x h; simp only [Reach] at h; rw [h]
  | succ m ih =>
    intro s x h
    rw [reach_succ] at h
    obtain ⟨b, hb, -, hr⟩ := h
    exact (branches_prefix s b hb).trans (ih _ _ hr)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_pos' (hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ)) (s : MState) :
    ∃ b ∈ branches P n evo s, b.1 ≠ 0 := by
  unfold branches
  split_ifs with h1
  · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
  · rcases hP : P[s.core.pc]? with _ | ins
    · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
    · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_cons_self, by simp⟩
      · split_ifs with hc
        · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
        · rename_i addr tm
          set τ := s.core.regs tm
          have hτ : 0 ≤ τ := by
            by_contra hneg; exact hc (Or.inl (lt_of_not_ge hneg))
          set A : Pauli n := fun i => ⟨(s.intMem (s.core.ptrs addr + i)).toNat % 4, Nat.mod_lt _ (by norm_num)⟩
          set v : Qubits n := fun i => decide (s.intMem (s.core.ptrs addr + (n + i)) = 1)
          set B : Pauli n := fun i => ⟨(s.intMem (s.core.ptrs addr + (2 * n + i))).toNat % 4,
            Nat.mod_lt _ (by norm_num)⟩
          have hsum := bornAmp_re_sum (evo τ) (hevo τ hτ) A v B
          obtain ⟨w, -, hw⟩ : ∃ w ∈ (Finset.univ : Finset (Qubits n)), 0 < (bornAmp (evo τ) A v B w).re := by
            by_contra hc'
            push Not at hc'
            have : ∑ w : Qubits n, (bornAmp (evo τ) A v B w).re ≤ 0 :=
              Finset.sum_nonpos fun w hw => hc' w hw
            linarith
          refine ⟨_, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), rfl⟩, ?_⟩
          simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact hw
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_ext' (hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ)) :
    ∀ (d : ℕ) (s : MState), ∃ y, Reach P n evo d s y := by
  intro d
  induction d with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ d ih =>
    intro s
    obtain ⟨b, hb, hb0⟩ := branches_pos' (P := P) hevo s
    obtain ⟨y, hy⟩ := ih b.2
    exact ⟨y, by rw [reach_succ]; exact ⟨b, hb, hb0, hy⟩⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma dur_prefix_of (hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ)) (s0 : MState) (M d : ℕ) (s : MState)
    (hs : Reach P n evo M s0 s) : ∃ y, Reach P n evo (M + d) s0 y ∧ s.durations <+: y.durations := by
  obtain ⟨y, hy⟩ := reach_ext' (P := P) hevo d s
  exact ⟨y, (reach_add d M s0 y).2 ⟨s, hs, hy⟩, reach_prefix d s y hy⟩
end LindbladStructLearn.Mach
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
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
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uc_ge_one : ∀ m : ℕ, 1 ≤ uc m
  | 0 => by simp [uc]
  | m + 1 => by have := uc_ge_one m; simp only [uc]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uD_nonneg : ∀ m : ℕ, 0 ≤ uD m
  | 0 => by simp [uD]
  | m + 1 => by have := uD_nonneg m; simp only [uD]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uB_nonneg : ∀ m : ℕ, 0 ≤ uB m
  | 0 => le_rfl
  | m + 1 => by
    have := uB_nonneg m
    simp only [uB]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma CG_nonneg (m : ℕ) : 0 ≤ CG m := by
  have := uB_nonneg m; unfold CG; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_pos (k : ℕ) : 0 < KK k := by
  have := uD_nonneg k; have := uc_ge_one k; have := CG_nonneg k
  unfold KK; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uS_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uS m M := by
  induction m with
  | zero => simp [uS]
  | succ m ih =>
    simp only [uS]
    exact add_nonneg hM (mul_nonneg (by positivity) (mul_nonneg ih hM))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uL_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uL m M := by
  induction m with
  | zero => simp [uL]
  | succ m ih =>
    simp only [uL]
    have := uS_nonneg m M hM
    exact add_nonneg zero_le_one (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih hM) this))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma CK_nonneg (k : ℕ) : 0 ≤ CK k :=
  mul_nonneg (uL_nonneg _ _ (by positivity)) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma KK_le_KKq (k : ℕ) : KK k ≤ KKq k := by
  have e1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have e3 : Real.exp 3 ≤ 21 := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ ≤ 21 := by norm_num
  have hu : 0 ≤ uc k * 16 ^ k := mul_nonneg (le_trans zero_le_one (uc_ge_one k)) (by positivity)
  have hD := uD_nonneg k
  unfold KK KKq
  have a1 : 48 * Real.exp 1 * k * (uc k * 16 ^ k) ≤ 48 * 3 * k * (uc k * 16 ^ k) := by
    have : 0 ≤ (k : ℝ) * (uc k * 16 ^ k) := by positivity
    nlinarith
  have a2 : 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 ≤
      384 * 21 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by
    have : 0 ≤ (k : ℝ) ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by positivity
    nlinarith
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_pos (k : ℕ) (hk : 1 ≤ k) : 0 < c0K k := by
  have := lt_of_lt_of_le (KK_pos k) (KK_le_KKq k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold c0K
  exact lt_min (by positivity) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_le_one (k : ℕ) (hk : 1 ≤ k) : c0K k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma one_le_C1K (k : ℕ) (hk : 1 ≤ k) : 1 ≤ C1K k := by
  have h0 := c0K_pos k hk
  have h1 := c0K_le_one k hk
  have := CK_nonneg k
  have h256 : (1 : ℝ) ≤ 256 ^ k := one_le_pow₀ (by norm_num)
  unfold C1K
  rw [le_div_iff₀ h0]
  nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.step {k n : ℕ} {p : ℤ} {s0 s s' : MState} (h : EF k n p s0 s)
    (hP : ∀ q, Kp q → s'.core.ptrs q = s.core.ptrs q) (hR : ∀ q, Kr q → s'.core.regs q = s.core.regs q)
    (hI : ∀ w, ¬ InZones k w → s'.intMem w = s.intMem w)
    (hM : ∀ w, NotMb k n p w → s'.core.mem w = s.core.mem w) : EF k n p s0 s' :=
  ⟨fun q hq => (hP q hq).trans (h.ptrs q hq), fun q hq => (hR q hq).trans (h.regs q hq),
    fun w hw => (hI w hw).trans (h.int w hw), fun w hw => (hM w hw).trans (h.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_nil' : sq [] = skp := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_one' (a : Stmt2) : sq [a] = a := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_cc' (a b : Stmt2) (l : List Stmt2) : sq (a :: b :: l) = .seq a (sq (b :: l)) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.trans {p : ℤ} {s0 s1 s2 : MState} (h1 : Bs k n p s0 s1) (h2 : Bs k n p s1 s2) : Bs k n p s0 s2 :=
  ⟨fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), fun q hq => (h2.regs q hq).trans (h1.regs q hq),
    fun w hw => (h2.int w hw).trans (h1.int w hw), fun w hw => (h2.mem w hw).trans (h1.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.trans {p : ℤ} {Z : ℂ} {y1 y2 y3 : MState} {L1 L2 : List (ℕ × ℂ)} (h1 : WAcc k n p Z y1 y2 L1)
    (h2 : WAcc k n p Z y2 y3 L2) : WAcc k n p Z y1 y3 (L1 ++ L2) :=
  ⟨fun j hj => by rw [h2.1 j hj, h1.1 j hj, List.map_append, List.sum_append, add_assoc],
    fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.congr {p : ℤ} {Z : ℂ} {y1 y2 y1' y2' : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y1 y2 L)
    (e1 : y1'.core.mem = y1.core.mem) (e2 : y2'.core.mem = y2.core.mem) : WAcc k n p Z y1' y2' L :=
  ⟨fun j hj => by have := h.1 j hj; simp only [rdC, e1, e2] at this ⊢; exact this,
    fun a ha => by rw [e1, e2]; exact h.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UCtx.congr {k n : ℕ} {p : ℤ} {t : ℝ} {s s' : MState} (h : UCtx k n p t s)
    (hp : ∀ q, (q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447) → s'.core.ptrs q = s.core.ptrs q)
    (hr1 : s'.core.regs 532 = s.core.regs 532) (hr2 : s'.core.regs 550 = s.core.regs 550)
    (hi : s'.intMem = s.intMem) : UCtx k n p t s' :=
  { p0 := (hp 0 (by norm_num)).trans h.p0, p10 := (hp 10 (by norm_num)).trans h.p10,
    p11 := (hp 11 (by norm_num)).trans h.p11, p12 := (hp 12 (by norm_num)).trans h.p12,
    p14 := (hp 14 (by norm_num)).trans h.p14, p18 := (hp 18 (by norm_num)).trans h.p18,
    p43 := (hp 43 (by norm_num)).trans h.p43, p45 := (hp 45 (by norm_num)).trans h.p45,
    p46 := (hp 46 (by norm_num)).trans h.p46, p47 := (hp 47 (by norm_num)).trans h.p47,
    p401 := (hp 401 (by norm_num)).trans h.p401, p402 := (hp 402 (by norm_num)).trans h.p402,
    p404 := (hp 404 (by norm_num)).trans h.p404, p405 := (hp 405 (by norm_num)).trans h.p405,
    p447 := (hp 447 (by norm_num)).trans h.p447, r532 := hr1.trans h.r532, r550 := hr2.trans h.r550,
    tab := hi ▸ h.tab, recs := hi ▸ h.recs, tabs := hi ▸ h.tabs, hp := h.hp }
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma c0K11_pos (hk : 1 ≤ k) : 0 < c0K11 k := Urs.c0K_pos k hk
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma one_le_C1K11 (hk : 1 ≤ k) : 1 ≤ C1K11 k := Urs.one_le_C1K k hk
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma teta11 (hk : 1 ≤ k) (g ε : ℝ) (hg : 0 < g) (d : ℕ) (hd : 1 ≤ d) :
    c0K11 k / g * eta11 k g ε d = (1 / 2) ^ T11 g ε / (d * C1K11 k) := by
  have hc0 := c0K11_pos hk
  have hC1 := one_le_C1K11 hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold eta11
  field_simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma pairSupport_ne_of (Q : Pauli n × Pauli n) (hQ : Q.1 ≠ 0) : ∃ i, i ∈ pairSupport Q := by
  by_contra h
  push Not at h
  apply hQ
  funext i
  have := h i
  rw [mem_pairSupport] at this
  push Not at this
  exact this.1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma entry_le_b1N (x : Pauli n × Pauli n → ℂ) (Q : Pauli n × Pauli n) (hQ : Q.1 ≠ 0) : ‖x Q‖ ≤ b1Norm x := by
  classical
  obtain ⟨i, hi⟩ := pairSupport_ne_of Q hQ
  unfold b1Norm
  have h1 : ‖x Q‖₊ ≤ ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖x P‖₊ :=
    Finset.single_le_sum (f := fun P => ‖x P‖₊) (fun _ _ => bot_le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ, hi⟩)
  have h2 := Finset.le_sup (f := fun i : Fin n => ∑ P ∈ Finset.univ.filter
    (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P), ‖x P‖₊) (Finset.mem_univ i)
  have := h1.trans h2
  exact_mod_cast this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma b1_congr (x y : Pauli n × Pauli n → ℂ) (h : ∀ P : Pauli n × Pauli n, P.1 ≠ 0 → ‖x P‖ = ‖y P‖) :
    b1Norm x = b1Norm y := by
  unfold b1Norm
  congr 2
  funext i
  refine Finset.sum_congr rfl fun P hP => ?_
  have := h P (Finset.mem_filter.1 hP).2.1
  exact Subtype.ext this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma deg_zero_vanish (μ : Pauli n × Pauli n → ℂ) (h : deg μ ≤ 0) (P : Pauli n × Pauli n) (hP : P.1 ≠ 0) :
    μ P = 0 := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ := pairSupport_ne_of P hP
  have h1 : 0 < (Finset.univ.filter fun Q : Pauli n × Pauli n => Q.1 ≠ 0 ∧ i ∈ pairSupport Q ∧ μ Q ≠ 0).card :=
    Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP, hi, hne⟩⟩
  have h2 := Finset.le_sup (f := fun i : Fin n => (Finset.univ.filter fun Q : Pauli n × Pauli n =>
    Q.1 ≠ 0 ∧ i ∈ pairSupport Q ∧ μ Q ≠ 0).card) (Finset.mem_univ i)
  unfold deg at h
  have h3 := h2.trans h
  omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma zero_ok (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : b1Norm lam ≤ ε) (y : Pauli n × Pauli n → ℂ) (hy : ∀ Q, y Q = 0) :
    b1Norm (y - lam) ≤ ε ∧ ∀ Q, ‖y Q - lam Q‖ ≤ ε := by
  refine ⟨?_, fun Q => ?_⟩
  · rw [b1_congr (y - lam) lam (fun P _ => by rw [Pi.sub_apply, hy, zero_sub, norm_neg])]; exact hb
  · rw [hy, zero_sub, norm_neg]
    by_cases hQ : Q.1 = 0
    · have : Q = (0, Q.2) := by rw [← hQ]
      rw [this, hlam.1, norm_zero]; exact hε
    · exact (entry_le_b1N lam Q hQ).trans hb
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma b1_small_of_deg0 (lam : Pauli n × Pauli n → ℂ) (η : ℝ) (h : ApproxDegLe η lam 0) : b1Norm lam < η := by
  obtain ⟨μ, hμ, hd⟩ := h
  rw [b1_congr (lam - μ) lam (fun P hP => by rw [Pi.sub_apply, deg_zero_vanish μ hd P hP, sub_zero])] at hμ
  exact hμ
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma D1K_pos (hk : 1 ≤ k) : 0 < D1K k := by
  unfold D1K; have := c0K11_pos hk; have := one_le_C1K11 hk; positivity
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma D2K_pos (hk : 1 ≤ k) : 0 < D2K k := by
  unfold D2K; have := one_le_C1K11 hk; positivity
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement
set_option maxHeartbeats 16000000 in
theorem theorem_1_1_proof (k : ℕ) (hk : 1 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ P : Program, Admissible P ∧
      ∀ n : ℕ, 1 ≤ n → ∀ g : ℝ, 0 < g → ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ lam : Pauli n × Pauli n → ℂ, IsLindbladParams lam → IsKLocal k lam → b1Norm lam ≤ g →
        ApproxDegLe (ε / (100 * 16 ^ k)) lam d →
        let evo : ℝ → Super (Qubits n) (Qubits n) := fun τ => evolution (lindbladSuper lam) τ
        let ℓ : ℝ := 1 + max 0 (Real.log (g / ε))
        let R : ℝ := 1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * ℓ * Real.log (2 * n * ℓ / δ)
        let N : ℕ := ⌈C * R⌉₊
        (∀ s, Reach P n evo N (goalInput n d g ε δ) s → Halted s ∧ s.work ≤ N) ∧
        1 - ENNReal.ofReal δ ≤ mass P n evo N (goalInput n d g ε δ) (fun s => Halted s ∧
          b1Norm (decodeLindblad n k s - lam) ≤ ε ∧
          ∀ Q : Pauli n × Pauli n, ‖decodeLindblad n k s Q - lam Q‖ ≤ ε) ∧
        ∀ (M : ℕ) (s : MState), Reach P n evo M (goalInput n d g ε δ) s →
          s.durations.sum ≤ C * g * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 ∧
          (s.durations.length : ℝ) ≤ C * g ^ 2 * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 ∧
          ∀ τ ∈ s.durations, c / g ≤ τ := by
  obtain ⟨C0, hC0, hcost⟩ := cost11 k hk
  have hD1 := D1K_pos hk
  have hD2 := D2K_pos hk
  have hc0 := c0K11_pos hk
  refine ⟨C0 + D1K k + D2K k + 14, c0K11 k, by positivity, hc0, prog11 k, admissible_prog11 k, ?_⟩
  intro n hn g hg d ε hε δ hδ hδ1 lam hlam hloc hB1 hdeg evo ℓ R N
  set C := C0 + D1K k + D2K k + 14 with hCdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ) := fun τ hτ =>
    LindbladStructLearn.CPT.evolution_isChannel lam hlam τ hτ
  have hℓ : 1 ≤ ℓ := by have := le_max_left 0 (Real.log (g / ε)); show 1 ≤ 1 + max 0 (Real.log (g / ε)); linarith
  have hlogR : 0 ≤ Real.log (2 * n * ℓ / δ) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hδ]; nlinarith
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (n : ℝ) ^ k * (g * d / ε) ^ 2 * ℓ * Real.log (2 * n * ℓ / δ) := by
      have : (0 : ℝ) ≤ ℓ := by linarith
      positivity
    show 1 ≤ 1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * ℓ * Real.log (2 * n * ℓ / δ); linarith
  have hN14 : 14 ≤ N := by
    have : (14 : ℝ) ≤ C * R := by
      have : (14 : ℝ) ≤ C := by rw [hCdef]; linarith
      nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hlog0 : 0 ≤ Real.log (2 * n / δ) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hδ]; nlinarith
  by_cases hz : g ≤ ε ∨ d = 0
  ·
    obtain ⟨z, hreach, hzH, hzw, hzd, hdec, hmass⟩ := reach_zero11 (n := n) (k := k) d g ε δ hz
    have hb : b1Norm lam ≤ ε := by
      rcases hz with h1 | h1
      · exact hB1.trans h1
      · subst h1
        have := b1_small_of_deg0 lam _ hdeg
        have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
        have : ε / (100 * 16 ^ k) ≤ ε := div_le_self hε.le (by nlinarith)
        linarith
    refine ⟨fun s hs => ?_, ?_, fun M s hs => ?_⟩
    · rw [hreach evo N s hN14 hs]; exact ⟨hzH, by omega⟩
    · rw [hmass evo N hN14, if_pos]
      · exact tsub_le_self
      exact ⟨hzH, zero_ok lam hlam ε hε.le hb _ hdec⟩
    · obtain ⟨y, hy, hpre⟩ := dur_prefix_of hevo (goalInput n d g ε δ) M 14 s hs
      rw [hreach evo (M + 14) y (by omega) hy, hzd] at hpre
      rw [List.prefix_nil.1 hpre]
      refine ⟨?_, ?_, fun τ hτ => absurd hτ (by simp)⟩
      · simp only [List.sum_nil]; positivity
      · simp only [List.length_nil, Nat.cast_zero]; positivity
  ·
    push Not at hz
    obtain ⟨hεg, hd0⟩ := hz
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    set t : ℝ := c0K11 k / g with htdef
    set η : ℝ := eta11 k g ε d with hηdef
    have htηe : t * η = (1 / 2) ^ T11 g ε / (d * C1K11 k) := teta11 hk g ε hg d hd
    have htη : 0 < t * η := by rw [htηe]; have := one_le_C1K11 hk; positivity
    have h : 0 < (prmOf k n (T11 g ε) t η δ).teta := by rw [prm_teta]; exact htη
    obtain ⟨Cr, hCr, hNt0⟩ := hcost n hn g ε δ d hd hε hεg hδ hδ1 h
    have hNt : Ntot11 k n d g ε δ Cr ≤ N := by
      refine hNt0.trans ?_
      apply Nat.ceil_mono
      show C0 * R ≤ C * R
      have : C0 ≤ C := by rw [hCdef]; linarith
      nlinarith
    refine ⟨fun s hs => ?_, ?_, fun M s hs => ?_⟩
    · obtain ⟨s1, s2, -⟩ := reach_main11 hn hk g ε δ hg hε hδ hδ1 hεg d hd evo h Cr hCr N hNt s hs
      exact ⟨s1, s2.trans hNt⟩
    · exact prob_main11 hn hk g ε δ hg hε hδ hδ1 hεg lam hlam hloc hB1 d hd hdeg h Cr hCr N hNt
    · obtain ⟨y, hy, hpre⟩ := dur_prefix_of hevo (goalInput n d g ε δ) M (Ntot11 k n d g ε δ Cr) s hs
      obtain ⟨-, -, hyd⟩ := reach_main11 hn hk g ε δ hg hε hδ hδ1 hεg d hd evo h Cr hCr _ (by omega) y hy
      rw [hyd] at hpre
      obtain ⟨l, hl, hsl⟩ := List.sublist_replicate_iff.1 hpre.sublist
      rw [hsl]
      obtain ⟨b1, b2⟩ := dur11 hk hn g ε δ hg hε hεg hδ hδ1 d hd
      have hl' : (l : ℝ) ≤ (Mval k n t η δ : ℝ) := Nat.cast_le.2 hl
      have ht : 0 < t := by rw [htdef]; positivity
      refine ⟨?_, ?_, fun τ hτ => ?_⟩
      · rw [List.sum_replicate, nsmul_eq_mul]
        calc (l : ℝ) * t ≤ Mval k n t η δ * t := by gcongr
          _ ≤ D1K k * g * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 := b1
          _ ≤ C * g * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 := by
            gcongr; rw [hCdef]; linarith
      · rw [List.length_replicate]
        calc (l : ℝ) ≤ Mval k n t η δ := hl'
          _ ≤ D2K k * g ^ 2 * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 := b2
          _ ≤ C * g ^ 2 * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 := by
            gcongr; rw [hCdef]; linarith
      · rw [List.mem_replicate] at hτ
        rw [hτ.2]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn
open LindbladTolerant.Testing
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ P : Program, Admissible P ∧
      ∀ n : ℕ, 1 ≤ n → ∀ g : ℝ, 0 < g → ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ lam : Pauli n × Pauli n → ℂ, IsLindbladParams lam → IsKLocal k lam → b1Norm lam ≤ g →
        ApproxDegLe (ε / (100 * 16 ^ k)) lam d →
        let evo : ℝ → Super (Qubits n) (Qubits n) := fun τ => evolution (lindbladSuper lam) τ
        let ℓ : ℝ := 1 + max 0 (Real.log (g / ε))
        let R : ℝ := 1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * ℓ * Real.log (2 * n * ℓ / δ)
        let N : ℕ := ⌈C * R⌉₊
        (∀ s, Reach P n evo N (goalInput n d g ε δ) s → Halted s ∧ s.work ≤ N) ∧
        1 - ENNReal.ofReal δ ≤ mass P n evo N (goalInput n d g ε δ) (fun s => Halted s ∧
          b1Norm (decodeLindblad n k s - lam) ≤ ε ∧
          ∀ Q : Pauli n × Pauli n, ‖decodeLindblad n k s Q - lam Q‖ ≤ ε) ∧
        ∀ (M : ℕ) (s : MState), Reach P n evo M (goalInput n d g ε δ) s →
          s.durations.sum ≤ C * g * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 ∧
          (s.durations.length : ℝ) ≤ C * g ^ 2 * d ^ 2 * Real.log (2 * n / δ) / ε ^ 2 ∧
          ∀ τ ∈ s.durations, c / g ≤ τ :=
  LindbladStructLearn.Mach.M11.theorem_1_1_proof k hk
end LindbladStructLearn
