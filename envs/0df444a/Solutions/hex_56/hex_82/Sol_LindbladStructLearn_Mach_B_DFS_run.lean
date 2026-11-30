-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.DFS_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:44:06.330348+00:00
-- url     : https://prove2.me/submissions/7a9be7af-7e91-4e5e-a537-6c014e341331

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_1a.hex_7b.Thm_LindbladStructLearn_Mach_B_DFS_main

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
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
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
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem DFS_run (s : MState) (n k d m : ℕ) (hm : 1 ≤ m) (rA SC SB LCb NLb W STK : ℤ) (β : ℝ) (S : List ℤ)
    (h700 : s.core.ptrs 700 = rA) (h701 : s.core.ptrs 701 = SC) (h702 : s.core.ptrs 702 = SB)
    (h703 : s.core.ptrs 703 = m) (h704 : s.core.ptrs 704 = frameS k d m) (h705 : s.core.ptrs 705 = STK)
    (h706 : s.core.ptrs 706 = W) (h707 : s.core.ptrs 707 = LCb) (h708 : s.core.ptrs 708 = NLb)
    (h712 : s.core.ptrs 712 = 3 + m) (h713 : s.core.ptrs 713 = 3 + m + capB k d m)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h45 : s.core.ptrs 45 = 2) (h46 : s.core.ptrs 46 = k) (h47 : s.core.ptrs 47 = 4)
    (h600r : s.core.regs 600 = β)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W)
    (hS0 : ∀ q ∈ S, 0 < q) (hSnd : S.Nodup)
    (hrec : ∀ q ∈ rA :: S, RecBelow s.intMem k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL s.intMem q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
      1 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt s.intMem SC SB x ↔ t ∈ S ∧ x ∈ sitesL s.intMem t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ d)
    (hidxB : ∀ x : ℤ, 0 ≤ x → x < n → SC + x < LCb ∧ SB + x < LCb ∧ 0 ≤ s.intMem (SB + x) ∧
      ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → s.intMem (SB + x) + j < LCb)
    (hlay : 36 ≤ LCb ∧ LCb + m ≤ NLb ∧ NLb + k * d ≤ W ∧ W + LEAFi k m ≤ STK) :
    Runs DFS s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ DFSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ DFSr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < LCb → u.intMem a = s.intMem a) ∧ (∀ a, a < W → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) =
        LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) s.intMem k rA)
          (LindbladStructLearn.Gibbs.recP s.intMem k) (zF s.core.mem k β) m S.toFinset)
      (DFScost k d m) := by
  obtain ⟨h36, hLN, hNW, hWS⟩ := hlay
  have H : DH s n k d m rA SC SB LCb NLb W STK β S := ⟨hm, h700, h701, h702, h703, h704, h705, h706, h707, h708,
    h712, h713, h10, h11, h18, h45, h46, h47, h600r, hTab, hS0, hrec, hsite, hlet, hidx, hcnt, hidxB, h36, hLN,
    hNW, hWS⟩
  refine (DFS_main H).mono (fun u hu => hu) ?_
  unfold DFScost STEPb
  rw [show LEAFcost k m m + 7 * m + NEWLc k d m + 14 * frameS k d m + 98 + 2 =
    LEAFcost k m m + 7 * m + NEWLc k d m + 14 * frameS k d m + 100 by ring]
  omega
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
    ∀ (s : MState) (n k d m : ℕ) (hm : 1 ≤ m) (rA SC SB LCb NLb W STK : ℤ) (β : ℝ) (S : List ℤ)
    (h700 : s.core.ptrs 700 = rA) (h701 : s.core.ptrs 701 = SC) (h702 : s.core.ptrs 702 = SB)
    (h703 : s.core.ptrs 703 = m) (h704 : s.core.ptrs 704 = frameS k d m) (h705 : s.core.ptrs 705 = STK)
    (h706 : s.core.ptrs 706 = W) (h707 : s.core.ptrs 707 = LCb) (h708 : s.core.ptrs 708 = NLb)
    (h712 : s.core.ptrs 712 = 3 + m) (h713 : s.core.ptrs 713 = 3 + m + capB k d m)
    (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h45 : s.core.ptrs 45 = 2) (h46 : s.core.ptrs 46 = k) (h47 : s.core.ptrs 47 = 4)
    (h600r : s.core.regs 600 = β)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W)
    (hS0 : ∀ q ∈ S, 0 < q) (hSnd : S.Nodup)
    (hrec : ∀ q ∈ rA :: S, RecBelow s.intMem k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL s.intMem q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
      1 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt s.intMem SC SB x ↔ t ∈ S ∧ x ∈ sitesL s.intMem t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ d)
    (hidxB : ∀ x : ℤ, 0 ≤ x → x < n → SC + x < LCb ∧ SB + x < LCb ∧ 0 ≤ s.intMem (SB + x) ∧
      ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → s.intMem (SB + x) + j < LCb)
    (hlay : 36 ≤ LCb ∧ LCb + m ≤ NLb ∧ NLb + k * d ≤ W ∧ W + LEAFi k m ≤ STK),
    Runs DFS s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ DFSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ DFSr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < LCb → u.intMem a = s.intMem a) ∧ (∀ a, a < W → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) =
        LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) s.intMem k rA)
          (LindbladStructLearn.Gibbs.recP s.intMem k) (zF s.core.mem k β) m S.toFinset)
      (DFScost k d m) :=
  @LindbladStructLearn.Mach.B.DFS_run
end LindbladStructLearn.Mach.B
