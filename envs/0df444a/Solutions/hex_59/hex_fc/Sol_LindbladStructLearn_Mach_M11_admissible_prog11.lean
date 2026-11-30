-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.admissible_prog11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:08:09.254056+00:00
-- url     : https://prove2.me/submissions/4be09309-9152-4194-85f1-a3a4ff3509fa

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_a0.hex_cd.Thm_LindbladStructLearn_Mach_B_admissible_prog55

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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.adm_comp (st : Stmt) (h : st.Adm) : ∀ base, ∀ op ∈ st.comp base, AdmI op := by
  induction st with
  | ins i => intro base op hop; simp [Stmt.comp] at hop; subst hop; exact h
  | seq a b iha ihb =>
    intro base op hop; simp only [Stmt.comp, List.mem_append] at hop
    rcases hop with hop | hop
    · exact iha h.1 _ op hop
    · exact ihb h.2 _ op hop
  | loop x y b ih =>
    intro base op hop; simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | hop) | hop
    · subst hop; trivial
    · exact ih h _ op hop
    · subst hop; trivial
  | ite x y a b iha ihb =>
    intro base op hop; simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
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
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma Stmt2.adm_comp (st : Stmt2) (h : Stmt2.Adm st) : ∀ base, ∀ op ∈ st.comp base, AdmI op := by
  induction st with
  | ins i => intro base op hop; simp [Stmt2.comp] at hop; subst hop; exact h
  | seq a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append] at hop
    rcases hop with hop | hop
    · exact iha h.1 _ op hop
    · exact ihb h.2 _ op hop
  | loop x y b ih =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | hop) | hop
    · subst hop; trivial
    · exact ih h _ op hop
    · subst hop; trivial
  | ite x y a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
  | iteR r a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_ofNat (m : ℕ) [m.AtLeastTwo] : ∃ q : ℚ, (OfNat.ofNat m : ℝ) = (q : ℝ) := ⟨OfNat.ofNat m, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_zero : ∃ q : ℚ, (0 : ℝ) = (q : ℝ) := ⟨0, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_one : ∃ q : ℚ, (1 : ℝ) = (q : ℝ) := ⟨1, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_div {a b : ℝ} (ha : ∃ q : ℚ, a = q) (hb : ∃ q : ℚ, b = q) : ∃ q : ℚ, a / b = q := by
  obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb; exact ⟨p / q, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_neg {a : ℝ} (ha : ∃ q : ℚ, a = q) : ∃ q : ℚ, -a = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨-p, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_inv {a : ℝ} (ha : ∃ q : ℚ, a = q) : ∃ q : ℚ, a⁻¹ = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨p⁻¹, by push_cast; rfl⟩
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
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_nat (m : ℕ) : IsQ m := ⟨m, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_ofNat (m : ℕ) [m.AtLeastTwo] : IsQ (OfNat.ofNat m) := ⟨m, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_one : IsQ 1 := ⟨1, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_zero : IsQ 0 := ⟨0, by push_cast; rfl⟩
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
open LindbladStructLearn.Urs
lemma IsQ.pow {x : ℝ} (hx : IsQ x) (m : ℕ) : IsQ (x ^ m) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ m, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.min {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hy
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_uc : ∀ m : ℕ, IsQ (uc m)
  | 0 => by simp only [uc]; exact isQ_one
  | m + 1 => by simp only [uc]; exact ((isQ_ofNat 2).mul (isQ_uc m)).add isQ_one
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_uD : ∀ m : ℕ, IsQ (uD m)
  | 0 => by simp only [uD]; exact isQ_zero
  | m + 1 => by simp only [uD]; exact isQ_one.add (((isQ_ofNat 2).pow _).mul (isQ_uD m))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_uB : ∀ m : ℕ, IsQ (uB m)
  | 0 => by simp only [uB]; exact isQ_zero
  | m + 1 => by simp only [uB]; exact (isQ_ofNat 2).add (((isQ_ofNat 2).pow _).mul (isQ_uB m))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_uS (M : ℝ) (hM : IsQ M) : ∀ m : ℕ, IsQ (uS m M)
  | 0 => by simp only [uS]; exact isQ_zero
  | m + 1 => by simp only [uS]; exact hM.add (((isQ_ofNat 2).pow _).mul ((isQ_uS M hM m).mul hM))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_uL (M : ℝ) (hM : IsQ M) : ∀ m : ℕ, IsQ (uL m M)
  | 0 => by simp only [uL]; exact isQ_zero
  | m + 1 => by
    simp only [uL]
    exact isQ_one.add (((isQ_ofNat 2).pow _).mul (((isQ_uL M hM m).mul hM).add (isQ_uS M hM m)))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_c0K (k : ℕ) : IsQ (c0K k) := by
  unfold c0K KKq CG
  have h16 : IsQ ((16 : ℝ) ^ k) := (isQ_ofNat 16).pow k
  have hk := isQ_nat k
  have hKK : IsQ (32 + 48 * 3 * (k : ℝ) * (uc k * 16 ^ k) + 3 * 16 ^ k * (64 * (uB k + 1)) +
      384 * 21 * (k : ℝ) ^ 2 * uD k * (uc k * 16 ^ k) ^ 2) := by
    refine (((isQ_ofNat 32).add ?_).add ?_).add ?_
    · exact (((isQ_ofNat 48).mul (isQ_ofNat 3)).mul hk).mul ((isQ_uc k).mul h16)
    · exact ((isQ_ofNat 3).mul h16).mul ((isQ_ofNat 64).mul ((isQ_uB k).add isQ_one))
    · exact ((((isQ_ofNat 384).mul (isQ_ofNat 21)).mul (hk.pow 2)).mul (isQ_uD k)).mul
        (((isQ_uc k).mul h16).pow 2)
  exact (isQ_one.div (((isQ_ofNat 1000).mul h16).mul hKK)).min (isQ_one.div ((isQ_ofNat 36).mul hk))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma isQ_C1K (k : ℕ) : IsQ (C1K k) := by
  unfold C1K CK
  have h4 : IsQ (4 * (4 : ℝ) ^ k) := (isQ_ofNat 4).mul ((isQ_ofNat 4).pow k)
  exact (((isQ_ofNat 384000).mul ((isQ_ofNat 256).pow k)).mul
    (((isQ_uL _ h4 k).mul ((isQ_ofNat 4).pow k)).add isQ_one)).div (isQ_c0K k)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma CLR_adm (k z : ℕ) : Stmt2.Adm (CLR k z) := by
  simp [CLR, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma INC_adm (k z : ℕ) : Stmt2.Adm (INC k z) := by
  simp [INC, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma INC4_adm (k z : ℕ) : Stmt2.Adm (INC4 k z) := by
  simp [INC4, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma POW2_adm  : Stmt2.Adm (POW2) := by
  simp [POW2, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma LOOK_adm (k z : ℕ) : Stmt2.Adm (LOOK k z) := by
  simp [LOOK, lookBody, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma IDXT_adm  : Stmt2.Adm (IDXT) := by
  simp [IDXT, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma zFill_adm (a b c d : ℕ) : Stmt2.Adm (zFill a b c d) := by
  simp [zFill, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma RESTR_adm (k z : ℕ) : Stmt2.Adm (RESTR k z) := by
  simp [RESTR, rCopy, rBody, zFill_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma PASS1_adm  : Stmt2.Adm (PASS1) := by
  simp [PASS1, P1BODY, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma EPLOOK_adm (k : ℕ) : Stmt2.Adm (EPLOOK k) := by
  simp [EPLOOK, LOOK_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma TPBUILD_adm (k : ℕ) : Stmt2.Adm (TPBUILD k) := by
  simp [TPBUILD, tpStep, zFill_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma TPBODY_adm (k : ℕ) : Stmt2.Adm (TPBODY k) := by
  simp [TPBODY, INC4_adm, TPBUILD_adm, LOOK_adm, ROTSUB, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma EPTP_adm (k : ℕ) : Stmt2.Adm (EPTP k) := by
  simp [EPTP, CLR_adm, TPBODY_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma EPBODY_adm (k : ℕ) : Stmt2.Adm (EPBODY k) := by
  simp [EPBODY, RESTR_adm, EPONE, EPLOOK_adm, EPTP_adm, STOREEP, INC_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma EPP_adm (k : ℕ) : Stmt2.Adm (EPP k) := by
  simp [EPP, POW2_adm, CLR_adm, EPBODY_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma SUBCHK_adm (k : ℕ) : Stmt2.Adm (SUBCHK k) := by
  simp [SUBCHK, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma VBODY_adm (k : ℕ) : Stmt2.Adm (VBODY k) := by
  simp [VBODY, SUBCHK_adm, VCOMP, INC_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma UCOMP_adm (k : ℕ) : Stmt2.Adm (UCOMP k) := by
  simp [UCOMP, CLR_adm, VBODY_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma URSP_adm (k : ℕ) : Stmt2.Adm (URSP k) := by
  simp [URSP, UBODY, UCOMP_adm, INC_adm, CLR_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma PASS2_adm (k : ℕ) : Stmt2.Adm (PASS2 k) := by
  simp [PASS2, P2BODY, IDXT_adm, ZZERO, EPP_adm, URSP_adm, FZ, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma EQCHK_adm (k : ℕ) : Stmt2.Adm (EQCHK k) := by
  simp [EQCHK, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma WBODY_adm (k : ℕ) : Stmt2.Adm (WBODY k) := by
  simp [WBODY, EQCHK_adm, RESTR_adm, WLOOK, WTRANS, TRANS, LOOK_adm, ADDW, INC_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma XCOMP_adm (k : ℕ) : Stmt2.Adm (XCOMP k) := by
  simp [XCOMP, xStep, zFill_adm, LOOK_adm, ADDWC, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma EXTRA_adm (k : ℕ) : Stmt2.Adm (EXTRA k) := by
  simp [EXTRA, XCOMP_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma PASS3_adm (k : ℕ) : Stmt2.Adm (PASS3 k) := by
  simp [PASS3, P3BODY, IDXT_adm, PCOMP, POW2_adm, CLR_adm, WBODY_adm, EXTRA_adm, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma PASS4_adm  : Stmt2.Adm (PASS4) := by
  simp [PASS4, P4BODY, IDXT_adm, P4COMP, P4STORE, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma UPD11_adm (k : ℕ) : Stmt2.Adm (UPD11 k) := by
  simp [UPD11, SETUP, PASS1_adm, PASS2_adm, PASS3_adm, PASS4_adm, CTRL, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma PRE11a_adm  : Stmt2.Adm (PRE11a) := by
  simp [PRE11a, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma TABS_adm (k : ℕ) : Stmt2.Adm (TABS k) := by
  simp [TABS, TBODY, tFill, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, p2r, ptrR, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma exQ_c0K11 (k : ℕ) : ∃ q : ℚ, c0K11 k = q := isQ_c0K k
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma exQ_C1K11 (k : ℕ) : ∃ q : ℚ, C1K11 k = q := isQ_C1K k
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma exQ_mul' {a b : ℝ} (ha : ∃ q : ℚ, a = q) (hb : ∃ q : ℚ, b = q) : ∃ q : ℚ, a * b = q := by
  obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb; exact ⟨p * q, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma exQ_pow' {a : ℝ} (ha : ∃ q : ℚ, a = q) (m : ℕ) : ∃ q : ℚ, a ^ m = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨p ^ m, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma PRE11b_adm (k : ℕ) : Stmt2.Adm (PRE11b k) := by
  simp only [PRE11b, dbl11, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad,
    rsu, rmu, rdi, skp, ptrR, true_and, and_true]
  refine ⟨exQ_zero, exQ_one, exQ_div exQ_one (exQ_ofNat 2), exQ_c0K11 k,
    exQ_div exQ_one (exQ_mul' (exQ_C1K11 k) (exQ_c0K11 k))⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma INIT11_adm (k : ℕ) : Stmt2.Adm (INIT11 k) := by
  simp only [INIT11, I0BODY, B.sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad,
    rsu, rmu, rdi, skp, true_and, and_true, TABS_adm]
  refine ⟨exQ_zero, exQ_mul' (exQ_C1K11 k) (exQ_c0K11 k), exQ_one,
    exQ_div exQ_one (exQ_mul' (exQ_ofNat 800) (exQ_pow' (exQ_ofNat 16) k)), exQ_div exQ_one (exQ_ofNat 4)⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma tail11_adm (k : ℕ) : ∀ op ∈ tail11 k, AdmI op := by
  unfold tail11
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  repeat' apply And.intro
  all_goals first
    | exact Stmt2.adm_comp _ PRE11a_adm _
    | exact Stmt2.adm_comp _ (PRE11b_adm k) _
    | exact Stmt2.adm_comp _ (INIT11_adm k) _
    | exact Stmt2.adm_comp _ (UPD11_adm k) _
    | trivial
    | (intro x hx; cases hx)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
theorem admissible_prog11 (k : ℕ) : Admissible (prog11 k) := by
  intro op hop
  show AdmI op
  unfold prog11 at hop
  rcases List.mem_append.1 hop with h1 | h2
  · rcases List.mem_or_eq_of_mem_set h1 with h | h
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · rcases List.mem_or_eq_of_mem_set h with h | h
        · exact admissible_prog55 k op h
        · subst h; trivial
      · subst h; trivial
    · subst h; trivial
  · exact tail11_adm k op h2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
theorem _root_.solution :
    ∀ (k : ℕ),
    Admissible (prog11 k) :=
  @LindbladStructLearn.Mach.M11.admissible_prog11
end LindbladStructLearn.Mach.M11
