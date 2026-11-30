-- Prove2me | solution 1 for LindbladStructLearn.Urs.Wt_Kf_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:20.949033+00:00
-- url     : https://prove2.me/submissions/1a761774-327a-44be-a2a4-6f9934831691

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_5e.hex_ac.Thm_LindbladStructLearn_Urs_Ef_Wt_bound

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
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_insert (Z : Finset V → ℂ) {a : V} {X : Finset V} (ha : a ∉ X) :
    Wt Z (insert a X) = Wt (fun Y => Z (insert a Y)) X - Wt Z X := by
  unfold Wt
  rw [Finset.sum_powerset_insert ha, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ Y = insert a (X \ Y) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩; · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha (hY' h)⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [this, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_sdiff.1 h).1), pow_succ]
    ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ insert a Y = X \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · subst h; exact ha h1
        · exact h2 h
    rw [this]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma moebius (T : Finset V) : ∀ Z : Finset V → ℂ, ∑ X ∈ T.powerset, Wt Z X = Z T := by
  induction T using Finset.induction_on with
  | empty => intro Z; simp [Wt]
  | insert a T ha ih =>
    intro Z
    rw [Finset.sum_powerset_insert ha]
    have h2 : ∑ X ∈ T.powerset, Wt Z (insert a X) =
        ∑ X ∈ T.powerset, (Wt (fun Y => Z (insert a Y)) X - Wt Z X) := by
      refine Finset.sum_congr rfl fun X hX => ?_
      exact Wt_insert Z (fun h => ha (Finset.mem_powerset.1 hX h))
    rw [h2, Finset.sum_sub_distrib, ih Z, ih (fun Y => Z (insert a Y))]
    ring
end LindbladStructLearn.Gibbs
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
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Wt_sum {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ) (X : Finset ι) :
    Wt (fun Y => ∑ a ∈ s, F a Y) X = ∑ a ∈ s, Wt (F a) X := by
  unfold Wt
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_empty (E : Finset α → ℂ) : urs E ∅ = 0 := by
  rw [urs, dif_neg (by simp)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_unfold (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty) :
    urs E S = E S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [urs, dif_pos hS]
  congr 1
  exact Finset.sum_attach _ (fun V => urs E V * E (S \ V))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_add (f g : Finset ι → ℂ) (C : Finset ι) :
    Wt (fun Y => f Y + g Y) C = Wt f C + Wt g C := by
  unfold Wt; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_sub (f g : Finset ι → ℂ) (C : Finset ι) :
    Wt (fun Y => f Y - g Y) C = Wt f C - Wt g C := by
  unfold Wt; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_sum {κ : Type*} (s : Finset κ) (f : κ → Finset ι → ℂ) (C : Finset ι) :
    Wt (fun Y => ∑ j ∈ s, f j Y) C = ∑ j ∈ s, Wt (f j) C := by
  unfold Wt
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_congr (f g : Finset ι → ℂ) (C : Finset ι) (h : ∀ Y ⊆ C, f Y = g Y) :
    Wt f C = Wt g C := by
  unfold Wt
  exact Finset.sum_congr rfl fun Y hY => by rw [h Y (Finset.mem_powerset.1 hY)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_sum_subsets (C : Finset ι) : ∀ h : Finset ι → ℂ,
    Wt (fun Y => ∑ X ∈ Y.powerset, h X) C = h C := by
  induction C using Finset.induction_on with
  | empty => intro h; simp [Wt]
  | insert a C ha ih =>
    intro h
    rw [Wt_insert _ ha]
    have e : Wt (fun Y => ∑ X ∈ (insert a Y).powerset, h X) C =
        Wt (fun Y => ∑ X ∈ Y.powerset, h X + ∑ X ∈ Y.powerset, h (insert a X)) C := by
      apply Wt_congr
      intro Y hY
      rw [Finset.sum_powerset_insert (fun h' => ha (hY h'))]
    rw [e, Wt_add, ih h, ih (fun X => h (insert a X))]
    ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma sum_cover_eq (T : Finset ι) (F : Finset ι → Finset ι → ℂ) :
    ∑ X ∈ T.powerset, ∑ A ∈ X.powerset, ∑ B ∈ X.powerset.filter (fun B => A ∪ B = X), F A B =
      ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, F A B := by
  have hpt : ∀ X ∈ T.powerset, ∑ A ∈ X.powerset, ∑ B ∈ X.powerset.filter (fun B => A ∪ B = X), F A B =
      ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, if A ∪ B = X then F A B else 0 := by
    intro X hX
    rw [Finset.mem_powerset] at hX
    have inner : ∀ A, ∑ B ∈ X.powerset.filter (fun B => A ∪ B = X), F A B =
        ∑ B ∈ T.powerset, if A ∪ B = X then F A B else 0 := by
      intro A
      rw [Finset.sum_filter]
      refine Finset.sum_subset (Finset.powerset_mono.2 hX) fun B _ hB => ?_
      rw [if_neg]
      intro hAB; apply hB; rw [Finset.mem_powerset, ← hAB]; exact Finset.subset_union_right
    simp_rw [inner]
    refine Finset.sum_subset (Finset.powerset_mono.2 hX) fun A _ hA => ?_
    refine Finset.sum_eq_zero fun B _ => ?_
    rw [if_neg]
    intro hAB; apply hA; rw [Finset.mem_powerset, ← hAB]; exact Finset.subset_union_left
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.sum_ite_eq, if_pos]
  rw [Finset.mem_powerset] at hA hB ⊢
  exact Finset.union_subset hA hB
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_mul_cover (f g : Finset ι → ℂ) (C : Finset ι) :
    Wt (fun Y => f Y * g Y) C =
      ∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C), Wt f A * Wt g B := by
  have e : (fun Y => f Y * g Y) = fun Y => ∑ X ∈ Y.powerset,
      ∑ A ∈ X.powerset, ∑ B ∈ X.powerset.filter (fun B => A ∪ B = X), Wt f A * Wt g B := by
    funext Y
    rw [sum_cover_eq, ← Finset.sum_mul_sum, moebius, moebius]
  rw [e, Wt_sum_subsets C (fun X => ∑ A ∈ X.powerset,
    ∑ B ∈ X.powerset.filter (fun B => A ∪ B = X), Wt f A * Wt g B)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma prod_cover_le (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (A B C : Finset ι)
    (hA : A ⊆ C) (hB : B ⊆ C) (hAB : A ∪ B = C) :
    (∏ i ∈ A, r i) * ∏ i ∈ B, r i ≤ ∏ i ∈ C, r i := by
  have h1 : ∏ i ∈ C, r i = (∏ i ∈ C \ A, r i) * ∏ i ∈ A, r i := (Finset.prod_sdiff hA).symm
  have hsub : C \ A ⊆ B := by
    intro x hx; rw [Finset.mem_sdiff] at hx
    rw [← hAB, Finset.mem_union] at hx
    exact hx.1.resolve_left hx.2
  have h2 : ∏ i ∈ B, r i = (∏ i ∈ B \ (C \ A), r i) * ∏ i ∈ C \ A, r i := (Finset.prod_sdiff hsub).symm
  have h3 : ∏ i ∈ B \ (C \ A), r i ≤ 1 := Finset.prod_le_one (fun i _ => hr0 i) (fun i _ => hr1 i)
  have h4 : 0 ≤ ∏ i ∈ C \ A, r i := Finset.prod_nonneg fun i _ => hr0 i
  have h5 : 0 ≤ ∏ i ∈ A, r i := Finset.prod_nonneg fun i _ => hr0 i
  rw [h1, h2]
  have : (∏ i ∈ B \ (C \ A), r i) * ∏ i ∈ C \ A, r i ≤ ∏ i ∈ C \ A, r i := by nlinarith
  nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma sum_cover_pow (C : Finset ι) (a b : ℝ) :
    ∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C), a ^ A.card * b ^ B.card =
      (a + b + a * b) ^ C.card := by
  have hin : ∀ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C), a ^ A.card * b ^ B.card =
      (a * (1 + b)) ^ A.card * b ^ (C.card - A.card) := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    have hbij : ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C), a ^ A.card * b ^ B.card =
        ∑ D ∈ A.powerset, a ^ A.card * b ^ ((C \ A) ∪ D).card := by
      refine Finset.sum_nbij' (fun B => B ∩ A) (fun D => (C \ A) ∪ D) ?_ ?_ ?_ ?_ ?_
      · intro B _; simp [Finset.inter_subset_right]
      · intro D hD
        have hD : D ⊆ A := by simpa using hD
        simp only [Finset.mem_coe, Finset.coe_filter, Finset.mem_filter, Finset.mem_powerset, Set.mem_setOf_eq]
        refine ⟨Finset.union_subset Finset.sdiff_subset (hD.trans hA), ?_⟩
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | h | h)
          · exact hA h
          · exact h.1
          · exact hA (hD h)
        · intro h; by_cases hx : x ∈ A
          · exact Or.inl hx
          · exact Or.inr (Or.inl ⟨h, hx⟩)
      · intro B hB
        have hB : B ⊆ C ∧ A ∪ B = C := by simpa using hB
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
          · rw [← hB.2, Finset.mem_union] at h1; exact h1.resolve_left h2
          · exact h1
        · intro h; by_cases hx : x ∈ A
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl ⟨hB.1 h, hx⟩
      · intro D hD
        have hD : D ⊆ A := by simpa using hD
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨(⟨-, h⟩ | h), h'⟩
          · exact absurd h' h
          · exact h
        · intro h; exact ⟨Or.inr h, hD h⟩
      · intro B hB
        have hB : B ⊆ C ∧ A ∪ B = C := by simpa using hB
        congr 2
        congr 1
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · intro h; by_cases hx : x ∈ A
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl ⟨hB.1 h, hx⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
          · rw [← hB.2, Finset.mem_union] at h1; exact h1.resolve_left h2
          · exact h1
    rw [hbij]
    have hcard : ∀ D ∈ A.powerset, ((C \ A) ∪ D).card = (C.card - A.card) + D.card := by
      intro D hD
      rw [Finset.mem_powerset] at hD
      rw [Finset.card_union_of_disjoint, Finset.card_sdiff_of_subset hA]
      exact Finset.disjoint_of_subset_right hD Finset.sdiff_disjoint
    rw [Finset.sum_congr rfl fun D hD => by rw [hcard D hD, pow_add], ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h1 : ∑ D ∈ A.powerset, b ^ D.card = (b + 1) ^ A.card := by
      rw [← Finset.sum_pow_mul_eq_add_pow]
      exact Finset.sum_congr rfl fun D _ => by rw [one_pow, mul_one]
    rw [h1, mul_pow]; ring
  rw [Finset.sum_congr rfl hin, Finset.sum_pow_mul_eq_add_pow]
  ring_nf
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_mul_bound (f g : Finset ι → ℂ) (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (F G a b : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ A, ‖Wt f A‖ ≤ F * a ^ A.card * ∏ i ∈ A, r i)
    (hg : ∀ B, ‖Wt g B‖ ≤ G * b ^ B.card * ∏ i ∈ B, r i)
    (C : Finset ι) : ‖Wt (fun Y => f Y * g Y) C‖ ≤ F * G * (a + b + a * b) ^ C.card * ∏ i ∈ C, r i := by
  rw [Wt_mul_cover]
  have hP : 0 ≤ ∏ i ∈ C, r i := Finset.prod_nonneg fun i _ => hr0 i
  calc ‖∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C), Wt f A * Wt g B‖
      ≤ ∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C), ‖Wt f A * Wt g B‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => norm_sum_le _ _)
    _ ≤ ∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C),
          F * G * (∏ i ∈ C, r i) * (a ^ A.card * b ^ B.card) := by
        refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun B hB => ?_
        rw [Finset.mem_powerset] at hA
        rw [Finset.mem_filter, Finset.mem_powerset] at hB
        rw [norm_mul]
        have hpa : 0 ≤ ∏ i ∈ A, r i := Finset.prod_nonneg fun i _ => hr0 i
        have hpb : 0 ≤ ∏ i ∈ B, r i := Finset.prod_nonneg fun i _ => hr0 i
        have hc := prod_cover_le r hr0 hr1 A B C hA hB.1 hB.2
        have hA' := hf A; have hB' := hg B
        have e1 : 0 ≤ F * a ^ A.card := mul_nonneg hF (pow_nonneg ha _)
        have e2 : 0 ≤ G * b ^ B.card := mul_nonneg hG (pow_nonneg hb _)
        calc ‖Wt f A‖ * ‖Wt g B‖ ≤ (F * a ^ A.card * ∏ i ∈ A, r i) * (G * b ^ B.card * ∏ i ∈ B, r i) :=
              mul_le_mul hA' hB' (norm_nonneg _) (mul_nonneg e1 hpa)
          _ = (F * a ^ A.card) * (G * b ^ B.card) * ((∏ i ∈ A, r i) * ∏ i ∈ B, r i) := by ring
          _ ≤ (F * a ^ A.card) * (G * b ^ B.card) * ∏ i ∈ C, r i :=
              mul_le_mul_of_nonneg_left hc (mul_nonneg e1 e2)
          _ = F * G * (∏ i ∈ C, r i) * (a ^ A.card * b ^ B.card) := by ring
    _ = F * G * (a + b + a * b) ^ C.card * ∏ i ∈ C, r i := by
        have : ∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C),
            F * G * (∏ i ∈ C, r i) * (a ^ A.card * b ^ B.card) =
            F * G * (∏ i ∈ C, r i) * ∑ A ∈ C.powerset, ∑ B ∈ C.powerset.filter (fun B => A ∪ B = C),
              a ^ A.card * b ^ B.card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
        rw [this, sum_cover_pow]; ring
end LindbladStructLearn.Urs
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
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι] {α : Type*} [LinearOrder α]
theorem Wt_urs_bound' (m : ℕ) :
    ∀ (E : Finset ι → Finset α → ℂ) (S : Finset α), S.card ≤ m →
    ∀ (r : ι → ℝ), (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
    (∀ U ⊆ S, ∀ A : Finset ι, ‖Wt (fun Y => E Y U) A‖ ≤ ∏ i ∈ A, r i) →
    ∀ C : Finset ι, ‖Wt (fun Y => urs (E Y) S) C‖ ≤ uD m * uc m ^ C.card * ∏ i ∈ C, r i := by
  induction m with
  | zero =>
    intro E S hS r _ _ _ C
    have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst this
    simp only [urs_empty]
    have : Wt (fun _ : Finset ι => (0 : ℂ)) C = 0 := by simp [Wt]
    rw [this, norm_zero]; simp [uD]
  | succ m ih =>
    have hc : 1 ≤ uc m := uc_ge_one m
    have hD : 0 ≤ uD m := uD_nonneg m
    have hb := ih
    have euc : uc (m + 1) = 2 * uc m + 1 := rfl
    have euD : uD (m + 1) = 1 + 2 ^ (m + 1) * uD m := rfl
    rw [euc, euD]
    set c := uc m
    set D := uD m
    intro E S hS r hr0 hr1 hE C
    have hP : 0 ≤ ∏ i ∈ C, r i := Finset.prod_nonneg fun i _ => hr0 i
    have hpow : 1 ≤ (2 * c + 1) ^ C.card := one_le_pow₀ (by linarith)
    by_cases hSn : S.Nonempty
    · set Fs := S.powerset.filter (fun V => V ≠ S ∧ S.min' hSn ∈ V) with hFs
      have e : (fun Y => urs (E Y) S) =
          fun Y => E Y S - ∑ V ∈ Fs, urs (E Y) V * E Y (S \ V) := by
        funext Y; rw [urs_unfold _ S hSn]
      rw [e, Wt_sub, Wt_sum]
      have hterm : ∀ V ∈ Fs, ‖Wt (fun Y => urs (E Y) V * E Y (S \ V)) C‖ ≤
          D * 1 * (c + 1 + c * 1) ^ C.card * ∏ i ∈ C, r i := by
        intro V hV
        rw [hFs, Finset.mem_filter, Finset.mem_powerset] at hV
        have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
        have hVc : V.card ≤ m := by
          have := Finset.card_lt_card hss; omega
        refine Wt_mul_bound _ _ r hr0 hr1 D 1 c 1 hD zero_le_one (by linarith) zero_le_one ?_ ?_ C
        · exact hb E V hVc r hr0 hr1 (fun U hU A => hE U (hU.trans hV.1) A)
        · intro B; rw [one_pow, one_mul, one_mul]; exact hE (S \ V) Finset.sdiff_subset B
      have hcard : (Fs.card : ℝ) ≤ 2 ^ (m + 1) := by
        have h1 : Fs.card ≤ S.powerset.card := Finset.card_filter_le _ _
        rw [Finset.card_powerset] at h1
        have h2 : 2 ^ S.card ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hS
        exact_mod_cast h1.trans h2
      have hX : 0 ≤ D * (2 * c + 1) ^ C.card * ∏ i ∈ C, r i := by positivity
      calc ‖Wt (fun Y => E Y S) C - ∑ V ∈ Fs, Wt (fun Y => urs (E Y) V * E Y (S \ V)) C‖
          ≤ ‖Wt (fun Y => E Y S) C‖ + ∑ V ∈ Fs, ‖Wt (fun Y => urs (E Y) V * E Y (S \ V)) C‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ ∏ i ∈ C, r i + ∑ V ∈ Fs, D * (2 * c + 1) ^ C.card * ∏ i ∈ C, r i := by
            refine add_le_add (hE S subset_rfl C) (Finset.sum_le_sum fun V hV => ?_)
            refine (hterm V hV).trans (le_of_eq ?_); ring
        _ = ∏ i ∈ C, r i + Fs.card * (D * (2 * c + 1) ^ C.card * ∏ i ∈ C, r i) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * c + 1) ^ C.card * ∏ i ∈ C, r i + 2 ^ (m + 1) * (D * (2 * c + 1) ^ C.card * ∏ i ∈ C, r i) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right hcard hX)
            nlinarith
        _ = (1 + 2 ^ (m + 1) * D) * (2 * c + 1) ^ C.card * ∏ i ∈ C, r i := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      subst hSn
      simp only [urs_empty]
      have : Wt (fun _ : Finset ι => (0 : ℂ)) C = 0 := by simp [Wt]
      rw [this, norm_zero]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma exp_two_thirds_le : Real.exp (2 / 3) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  by_contra hc
  push_neg at hc
  have : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 := by
    exact pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h3] at this
  nlinarith [Real.exp_pos 1]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Wt_Kf_bound (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (hy : ∀ b, t * ‖y b‖ ≤ 1 / 3)
    (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ m) (C : Finset ι) :
    ‖Wt (fun Y => Kf T t y Y Q) C‖ ≤
      uD m * uc m ^ C.card * ∏ b ∈ C, (Real.exp (2 * t * ‖y b‖) - 1) := by
  refine Wt_urs_bound' m (fun Y U => Ef T t y Y (rpair U Q)) (pairSupport Q) hQ
    (fun b => Real.exp (2 * t * ‖y b‖) - 1) ?_ ?_ ?_ C
  · intro b
    have : 0 ≤ 2 * t * ‖y b‖ := by positivity
    have := Real.add_one_le_exp (2 * t * ‖y b‖)
    linarith
  · intro b
    have h1 : 2 * t * ‖y b‖ ≤ 2 / 3 := by linarith [hy b]
    have := Real.exp_le_exp.2 h1
    linarith [exp_two_thirds_le]
  · intro U _ A
    exact Ef_Wt_bound T t ht y (rpair U Q) A
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (hy : ∀ b, t * ‖y b‖ ≤ 1 / 3)
    (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ m) (C : Finset ι),
    ‖Wt (fun Y => Kf T t y Y Q) C‖ ≤
      uD m * uc m ^ C.card * ∏ b ∈ C, (Real.exp (2 * t * ‖y b‖) - 1) :=
  @LindbladStructLearn.Urs.Wt_Kf_bound
end LindbladStructLearn.Urs
