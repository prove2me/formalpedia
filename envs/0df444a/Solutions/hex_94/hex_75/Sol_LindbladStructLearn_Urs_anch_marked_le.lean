-- Prove2me | solution 1 for LindbladStructLearn.Urs.anch_marked_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:14:33.581049+00:00
-- url     : https://prove2.me/submissions/5110bb7e-50d8-43ec-959b-699bc6506659

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs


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
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma Rch.touch {X : Finset (Fin n)} {C : Finset ι} {c : ι} (h : Rch s X C c) :
    ∃ b ∈ C, ¬ Disjoint (s b) X := by
  induction h with
  | base hb hd => exact ⟨_, hb, hd⟩
  | step _ _ _ ih => exact ih
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma Rch.nonempty {X : Finset (Fin n)} {C : Finset ι} {c : ι} (h : Rch s X C c) :
    (s c).Nonempty := by
  cases h with
  | base _ hd =>
    obtain ⟨a, ha, -⟩ := Finset.not_disjoint_iff.1 hd
    exact ⟨a, ha⟩
  | step _ _ hd =>
    obtain ⟨a, -, ha⟩ := Finset.not_disjoint_iff.1 hd
    exact ⟨a, ha⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma rch_erase {X : Finset (Fin n)} {C : Finset ι} {f c : ι} (h : Rch s X C c) :
    c ≠ f → Rch s (X ∪ s f) (C.erase f) c := by
  induction h with
  | base hb hd =>
    intro hc
    exact Rch.base (Finset.mem_erase.2 ⟨hc, hb⟩) (fun h => hd (Finset.disjoint_union_right.1 h).1)
  | @step b c _ hcC hd ih =>
    intro hc
    by_cases hb : b = f
    · rw [hb] at hd
      exact Rch.base (Finset.mem_erase.2 ⟨hc, hcC⟩)
        (fun h => hd (Finset.disjoint_union_right.1 h).2.symm)
    · exact Rch.step (ih hb) (Finset.mem_erase.2 ⟨hc, hcC⟩) hd
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma rch_insert {X : Finset (Fin n)} {C : Finset ι} {f c : ι} (hf : ¬ Disjoint (s f) X)
    (h : Rch s (X ∪ s f) C c) : Rch s X (insert f C) c := by
  have hfR : Rch s X (insert f C) f := Rch.base (Finset.mem_insert_self _ _) hf
  induction h with
  | base hb hd =>
    rw [Finset.disjoint_union_right, not_and_or] at hd
    rcases hd with hd | hd
    · exact Rch.base (Finset.mem_insert_of_mem hb) hd
    · exact Rch.step hfR (Finset.mem_insert_of_mem hb) (fun h => hd h.symm)
  | step _ hcC hd ih => exact Rch.step ih (Finset.mem_insert_of_mem hcC) hd
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma anch_insert_iff {X : Finset (Fin n)} {C : Finset ι} {f : ι} (hf : ¬ Disjoint (s f) X)
    (hfC : f ∉ C) : Anch s X (insert f C) ↔ Anch s (X ∪ s f) C := by
  constructor
  · intro h b hb
    have hbf : b ≠ f := fun e => hfC (e ▸ hb)
    have := rch_erase (h b (Finset.mem_insert_of_mem hb)) hbf
    rwa [Finset.erase_insert hfC] at this
  · intro h b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Rch.base (Finset.mem_insert_self _ _) hf
    · exact rch_insert hf (h b hb)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma w_le_of_mem (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (G : ℝ)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G) {j : Fin n} {b : ι}
    (hb : j ∈ s b) : w b ≤ G :=
  (Finset.single_le_sum (fun c _ => hw c) (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)).trans (hG j)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma prod_add_ge (C : Finset ι) (w v : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (hv : ∀ b, 0 ≤ v b) :
    ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c ≤ ∏ c ∈ C, (w c + v c) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.erase_insert ha]
    have e : ∑ b ∈ C, v b * ∏ c ∈ (insert a C).erase b, w c =
        w a * ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun e => ha (e ▸ hb)
      rw [Finset.erase_insert_of_ne hab, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [e]
    have h1 : ∏ c ∈ C, w c ≤ ∏ c ∈ C, (w c + v c) :=
      Finset.prod_le_prod (fun c _ => hw c) (fun c _ => by linarith [hv c])
    have h2 := mul_le_mul_of_nonneg_left h1 (hv a)
    have h3 := mul_le_mul_of_nonneg_left ih (hw a)
    nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
variable (s)
theorem anch_sum_le (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (k : ℕ) (hk : ∀ b, (s b).card ≤ k) (G : ℝ)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G) (a : ℝ)
    (ha : Real.exp (a * k * G) ≤ a) (X : Finset (Fin n)) (Av : Finset ι) :
    ∑ C ∈ Av.powerset.filter (Anch s X), ∏ b ∈ C, w b ≤
      Real.exp (a * ∑ b ∈ Av.filter (fun b => ¬ Disjoint (s b) X), w b) := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  induction Av using Finset.strongInduction generalizing X with
  | H Av ih =>
    by_cases hex : ∃ f ∈ Av, ¬ Disjoint (s f) X
    · obtain ⟨f, hfA, hf⟩ := hex
      set A := Av.erase f with hA
      have hAv : Av = insert f A := (Finset.insert_erase hfA).symm
      have hfA' : f ∉ A := by rw [hA]; simp
      have hAs : A ⊂ Av := Finset.erase_ssubset hfA
      have ih1 := ih A hAs X
      have ih2 := ih A hAs (X ∪ s f)
      have hsum : ∑ C ∈ Av.powerset.filter (Anch s X), ∏ b ∈ C, w b =
          ∑ C ∈ A.powerset.filter (Anch s X), ∏ b ∈ C, w b +
            w f * ∑ C ∈ A.powerset.filter (Anch s (X ∪ s f)), ∏ b ∈ C, w b := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hAv,
          Finset.sum_powerset_insert hfA', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun C hC => ?_
        have hfC : f ∉ C := fun h => hfA' (Finset.mem_powerset.1 hC h)
        rw [anch_insert_iff hf hfC, Finset.prod_insert hfC]
        split_ifs <;> simp
      have hW : ∑ b ∈ Av.filter (fun b => ¬ Disjoint (s b) X), w b =
          w f + ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) X), w b := by
        rw [hAv, Finset.filter_insert, if_pos hf,
          Finset.sum_insert (fun h => hfA' (Finset.mem_filter.1 h).1)]
      have hG0 : 0 ≤ G := by
        obtain ⟨j, hj, -⟩ := Finset.not_disjoint_iff.1 hf
        exact le_trans (Finset.sum_nonneg fun b _ => hw b) (hG j)
      have hnn : ∀ b j, 0 ≤ (if j ∈ s b then w b else 0) := fun b j => by
        split_ifs
        · exact hw b
        · exact le_refl _
      have htouch : ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (s f)), w b ≤ k * G := by
        calc ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (s f)), w b
            ≤ ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (s f)),
                ∑ j ∈ s f, (if j ∈ s b then w b else 0) := by
              refine Finset.sum_le_sum fun b hb => ?_
              obtain ⟨j, hjb, hjf⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hb).2
              have e : (if j ∈ s b then w b else 0) = w b := if_pos hjb
              calc w b = (if j ∈ s b then w b else 0) := e.symm
                _ ≤ _ := Finset.single_le_sum (f := fun j => if j ∈ s b then w b else 0)
                  (fun j _ => hnn b j) hjf
          _ ≤ ∑ b, ∑ j ∈ s f, (if j ∈ s b then w b else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun b _ _ => Finset.sum_nonneg fun j _ => hnn b j)
          _ = ∑ j ∈ s f, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_filter]
          _ ≤ ∑ j ∈ s f, G := Finset.sum_le_sum fun j _ => hG j
          _ = (s f).card * G := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * G := mul_le_mul_of_nonneg_right (by exact_mod_cast hk f) hG0
      set F1 := A.filter (fun b => ¬ Disjoint (s b) X) with hF1
      set F2 := A.filter (fun b => ¬ Disjoint (s b) (s f)) with hF2
      have hW2 : ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (X ∪ s f)), w b ≤
          ∑ b ∈ F1, w b + k * G := by
        have hsub : A.filter (fun b => ¬ Disjoint (s b) (X ∪ s f)) ⊆ F1 ∪ F2 := by
          intro b hb
          rw [Finset.mem_filter, Finset.disjoint_union_right, not_and_or] at hb
          rw [Finset.mem_union, hF1, hF2, Finset.mem_filter, Finset.mem_filter]
          tauto
        have key : ∑ b ∈ F1 ∪ F2, w b + ∑ b ∈ F1 ∩ F2, w b = ∑ b ∈ F1, w b + ∑ b ∈ F2, w b :=
          Finset.sum_union_inter
        have h0 : 0 ≤ ∑ b ∈ F1 ∩ F2, w b := Finset.sum_nonneg fun b _ => hw b
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)
        linarith
      rw [hsum, hW]
      have hwf := hw f
      have e2 : ∑ C ∈ A.powerset.filter (Anch s (X ∪ s f)), ∏ b ∈ C, w b ≤
          Real.exp (a * ∑ b ∈ F1, w b) * Real.exp (a * k * G) := by
        refine ih2.trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hW2 ha0.le
        linarith
      have hexp := Real.add_one_le_exp (a * w f)
      have hE := Real.exp_pos (a * ∑ b ∈ F1, w b)
      calc _ ≤ Real.exp (a * ∑ b ∈ F1, w b) +
            w f * (Real.exp (a * ∑ b ∈ F1, w b) * Real.exp (a * k * G)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left e2 hwf)
        _ ≤ Real.exp (a * ∑ b ∈ F1, w b) + w f * (Real.exp (a * ∑ b ∈ F1, w b) * a) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hE.le) hwf)
        _ = Real.exp (a * ∑ b ∈ F1, w b) * (1 + a * w f) := by ring
        _ ≤ Real.exp (a * ∑ b ∈ F1, w b) * Real.exp (a * w f) :=
            mul_le_mul_of_nonneg_left (by linarith) hE.le
        _ = Real.exp (a * (w f + ∑ b ∈ F1, w b)) := by rw [← Real.exp_add]; congr 1; ring
    · push Not at hex
      have hfil : Av.powerset.filter (Anch s X) = {∅} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hC, hAn⟩
          by_contra hne
          obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hne
          obtain ⟨c, hc, hcX⟩ := (hAn b hb).touch
          exact hcX (hex c (hC hc))
        · rintro rfl
          exact ⟨Finset.empty_subset _, fun b hb => by simp at hb⟩
      have hfil2 : Av.filter (fun b => ¬ Disjoint (s b) X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb
        exact not_not.2 (hex b hb)
      rw [hfil, hfil2]
      simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
variable (s)
theorem anch_two_le (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (k : ℕ) (hk1 : 1 ≤ k) (hk : ∀ b, (s b).card ≤ k)
    (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G)
    (hsmall : 2 * Real.exp 1 * k * G ≤ 1) (i : Fin n) :
    ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card), ∏ b ∈ C, w b
      ≤ 2 * Real.exp 1 * (Real.exp 1 * k * G) ^ 2 := by
  have he := Real.exp_pos 1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  rcases hG0.lt_or_eq with hGp | hGz
  · set σ := 1 / (Real.exp 1 * k * G) with hσ
    have hσ0 : 0 < σ := by positivity
    have hq : Real.exp 1 * k * G * σ = 1 := by rw [hσ]; field_simp
    have hq1 : Real.exp 1 * k * G ≤ 1 := by nlinarith
    have hq0 : 0 ≤ Real.exp 1 * k * G := by positivity
    have key := anch_sum_le s (fun b => σ * w b) (fun b => mul_nonneg hσ0.le (hw b)) k hk (σ * G)
      (fun j => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hG j) hσ0.le)
      (Real.exp 1) (by
        have : Real.exp 1 * (k : ℝ) * (σ * G) = 1 := by linear_combination hq
        rw [this]) {i} Finset.univ
    have hR : Real.exp (Real.exp 1 *
        ∑ b ∈ Finset.univ.filter (fun b => ¬ Disjoint (s b) {i}), σ * w b) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.2
      simp only [Finset.disjoint_singleton_right, not_not]
      rw [← Finset.mul_sum]
      have h1 := hG i
      have h2 : Real.exp 1 * (σ * G) ≤ 1 := by
        have e1 : Real.exp 1 * (σ * G) * k = 1 := by linear_combination hq
        have e2 : Real.exp 1 * (σ * G) = 1 / k := by field_simp; linarith
        rw [e2, div_le_one hk0]; exact_mod_cast hk1
      calc Real.exp 1 * (σ * ∑ b ∈ Finset.univ.filter (fun b => i ∈ s b), w b)
          ≤ Real.exp 1 * (σ * G) := by gcongr
        _ ≤ 1 := h2
    calc ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
          ∏ b ∈ C, w b
        = ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
            (Real.exp 1 * k * G) ^ C.card * ∏ b ∈ C, (σ * w b) := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow, hq, one_pow,
            one_mul]
      _ ≤ ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
            (Real.exp 1 * k * G) ^ 2 * ∏ b ∈ C, (σ * w b) := by
          refine Finset.sum_le_sum fun C hC => ?_
          rw [Finset.mem_filter] at hC
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hC.2.2)
            (Finset.prod_nonneg fun b _ => mul_nonneg hσ0.le (hw b))
      _ = (Real.exp 1 * k * G) ^ 2 *
            ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
              ∏ b ∈ C, (σ * w b) := by rw [Finset.mul_sum]
      _ ≤ (Real.exp 1 * k * G) ^ 2 *
            ∑ C ∈ (Finset.univ : Finset ι).powerset.filter (Anch s {i}), ∏ b ∈ C, (σ * w b) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun C _ _ => Finset.prod_nonneg fun b _ => mul_nonneg hσ0.le (hw b))
          intro C hC
          rw [Finset.mem_filter] at hC ⊢
          exact ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hC.2.1⟩
      _ ≤ (Real.exp 1 * k * G) ^ 2 * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (key.trans hR) (sq_nonneg _)
      _ ≤ 2 * Real.exp 1 * (Real.exp 1 * k * G) ^ 2 := by nlinarith [sq_nonneg (Real.exp 1 * k * G)]
  · have hz : ∀ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
        ∏ b ∈ C, w b = 0 := by
      intro C hC
      rw [Finset.mem_filter] at hC
      have hpos : 0 < C.card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
      obtain ⟨c, hc, hcX⟩ := (hC.2.1 b hb).touch
      rw [Finset.disjoint_singleton_right, not_not] at hcX
      have h1 := w_le_of_mem w hw G hG hcX
      exact Finset.prod_eq_zero hc (le_antisymm (by linarith) (hw c))
    rw [Finset.sum_eq_zero hz]
    positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
variable (s)
theorem anch_marked_le (w v : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (hv : ∀ b, 0 ≤ v b) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ b, (s b).card ≤ k) (G D : ℝ) (hG0 : 0 ≤ G) (hD0 : 0 ≤ D)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G)
    (hD : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), v b ≤ D)
    (hsmall : 4 * Real.exp 1 * k * G ≤ 1) (i : Fin n) :
    ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
      ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c ≤ 8 * Real.exp 3 * k ^ 2 * G * D := by
  have he := Real.exp_pos 1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hRHS : 0 ≤ 8 * Real.exp 3 * (k : ℝ) ^ 2 * G * D :=
    mul_nonneg (mul_nonneg (by positivity) hG0) hD0
  by_cases hDz : D = 0
  · have hz : ∀ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
        ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c = 0 := by
      intro C hC
      rw [Finset.mem_filter] at hC
      refine Finset.sum_eq_zero fun b hb => ?_
      obtain ⟨j, hj⟩ := (hC.2.1 b hb).nonempty
      have h1 := w_le_of_mem v hv D hD hj
      have : v b = 0 := le_antisymm (by linarith) (hv b)
      rw [this, zero_mul]
    rw [Finset.sum_eq_zero hz]
    exact hRHS
  by_cases hGz : G = 0
  · have hz : ∀ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
        ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c = 0 := by
      intro C hC
      rw [Finset.mem_filter] at hC
      refine Finset.sum_eq_zero fun b hb => ?_
      have hcard : 0 < (C.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.1 hcard
      obtain ⟨j, hj⟩ := (hC.2.1 c (Finset.mem_of_mem_erase hc)).nonempty
      have h1 := w_le_of_mem w hw G hG hj
      have : w c = 0 := le_antisymm (by linarith) (hw c)
      rw [Finset.prod_eq_zero hc this, mul_zero]
    rw [Finset.sum_eq_zero hz]
    exact hRHS
  have hGp : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hGz)
  have hDp : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
  set τ := G / D with hτ
  have hτ0 : 0 < τ := div_pos hGp hDp
  have hτD : τ * D = G := by rw [hτ]; field_simp
  have key := anch_two_le s (fun b => w b + τ * v b)
    (fun b => add_nonneg (hw b) (mul_nonneg hτ0.le (hv b))) k hk1 hk (2 * G) (by linarith)
    (fun j => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := hG j
      have h2 := mul_le_mul_of_nonneg_left (hD j) hτ0.le
      linarith)
    (by linarith) i
  have hGne := hGp.ne'
  have hDne := hDp.ne'
  calc ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
        ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c
      = (1 / τ) * ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter
            (fun C => Anch s {i} C ∧ 2 ≤ C.card),
            ∑ b ∈ C, (τ * v b) * ∏ c ∈ C.erase b, w c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        field_simp
    _ ≤ (1 / τ) * ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter
            (fun C => Anch s {i} C ∧ 2 ≤ C.card), ∏ b ∈ C, (w b + τ * v b) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ => ?_) (by positivity)
        exact prod_add_ge C w (fun b => τ * v b) hw (fun b => mul_nonneg hτ0.le (hv b))
    _ ≤ (1 / τ) * (2 * Real.exp 1 * (Real.exp 1 * k * (2 * G)) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 8 * Real.exp 3 * k ^ 2 * G * D := by
        rw [hτ, show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        field_simp
        ring
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
theorem _root_.solution :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n)) (w v : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (hv : ∀ b, 0 ≤ v b) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ b, (s b).card ≤ k) (G D : ℝ) (hG0 : 0 ≤ G) (hD0 : 0 ≤ D)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G)
    (hD : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), v b ≤ D)
    (hsmall : 4 * Real.exp 1 * k * G ≤ 1) (i : Fin n),
    ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
      ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c ≤ 8 * Real.exp 3 * k ^ 2 * G * D :=
  @LindbladStructLearn.Urs.anch_marked_le
end LindbladStructLearn.Urs
