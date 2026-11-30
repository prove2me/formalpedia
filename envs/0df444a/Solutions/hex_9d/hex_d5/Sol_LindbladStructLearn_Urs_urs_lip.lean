-- Prove2me | solution 1 for LindbladStructLearn.Urs.urs_lip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:24.170786+00:00
-- url     : https://prove2.me/submissions/112bea80-39a4-4137-91d9-e6cdd5f04c97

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
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
theorem urs_sup (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : ∀ (E : Finset α → ℂ) (S : Finset α), S.card ≤ m →
    (∀ U ⊆ S, ‖E U‖ ≤ M) → ‖urs E S‖ ≤ uS m M := by
  induction m with
  | zero =>
    intro E S hS _
    have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst this; simp [urs_empty, uS]
  | succ m ih =>
    intro E S hS hE
    have hu := uS_nonneg m M hM
    by_cases hSn : S.Nonempty
    · rw [urs_unfold E S hSn]
      set Fs := S.powerset.filter (fun V => V ≠ S ∧ S.min' hSn ∈ V) with hFs
      have hterm : ∀ V ∈ Fs, ‖urs E V * E (S \ V)‖ ≤ uS m M * M := by
        intro V hV
        rw [hFs, Finset.mem_filter, Finset.mem_powerset] at hV
        have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
        have hVc : V.card ≤ m := by have := Finset.card_lt_card hss; omega
        rw [norm_mul]
        exact mul_le_mul (ih E V hVc fun U hU => hE U (hU.trans hV.1)) (hE _ Finset.sdiff_subset)
          (norm_nonneg _) hu
      have hcard : (Fs.card : ℝ) ≤ 2 ^ (m + 1) := by
        have h1 : Fs.card ≤ S.powerset.card := Finset.card_filter_le _ _
        rw [Finset.card_powerset] at h1
        have h2 : 2 ^ S.card ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hS
        exact_mod_cast h1.trans h2
      calc ‖E S - ∑ V ∈ Fs, urs E V * E (S \ V)‖
          ≤ ‖E S‖ + ∑ V ∈ Fs, ‖urs E V * E (S \ V)‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ M + ∑ V ∈ Fs, uS m M * M := add_le_add (hE S subset_rfl) (Finset.sum_le_sum hterm)
        _ = M + Fs.card * (uS m M * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M + 2 ^ (m + 1) * (uS m M * M) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (mul_nonneg hu hM))
        _ = uS (m + 1) M := by simp only [uS]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      subst hSn; simp only [urs_empty, norm_zero]
      exact uS_nonneg _ _ hM
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
theorem urs_lip (m : ℕ) (M : ℝ) (hM : 1 ≤ M) (E E' : Finset α → ℂ) (S : Finset α) (hS : S.card ≤ m)
    (hE : ∀ U ⊆ S, ‖E U‖ ≤ M) (hE' : ∀ U ⊆ S, ‖E' U‖ ≤ M) (δ : ℝ)
    (hδ : ∀ U ⊆ S, ‖E U - E' U‖ ≤ δ) :
    ‖urs E S - urs E' S‖ ≤ uL m M * δ := by
  have hM0 : 0 ≤ M := by linarith
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ ∅ (Finset.empty_subset _))
  induction m generalizing S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst this; simp [urs_empty, uL]
  | succ m ih =>
    by_cases hSn : S.Nonempty
    · rw [urs_unfold E S hSn, urs_unfold E' S hSn]
      set Fs := S.powerset.filter (fun V => V ≠ S ∧ S.min' hSn ∈ V) with hFs
      have hterm : ∀ V ∈ Fs, ‖urs E V * E (S \ V) - urs E' V * E' (S \ V)‖ ≤
          uL m M * δ * M + uS m M * δ := by
        intro V hV
        rw [hFs, Finset.mem_filter, Finset.mem_powerset] at hV
        have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
        have hVc : V.card ≤ m := by have := Finset.card_lt_card hss; omega
        have h1 := ih V hVc (fun U hU => hE U (hU.trans hV.1)) (fun U hU => hE' U (hU.trans hV.1))
          (fun U hU => hδ U (hU.trans hV.1))
        have h2 := urs_sup m M hM0 E' V hVc (fun U hU => hE' U (hU.trans hV.1))
        have h3 := hE (S \ V) Finset.sdiff_subset
        have h4 := hδ (S \ V) Finset.sdiff_subset
        have e : urs E V * E (S \ V) - urs E' V * E' (S \ V) =
            (urs E V - urs E' V) * E (S \ V) + urs E' V * (E (S \ V) - E' (S \ V)) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg (uL_nonneg _ _ hM0) hδ0))
          (mul_le_mul h2 h4 (norm_nonneg _) (uS_nonneg _ _ hM0))
      have hcard : (Fs.card : ℝ) ≤ 2 ^ (m + 1) := by
        have h1 : Fs.card ≤ S.powerset.card := Finset.card_filter_le _ _
        rw [Finset.card_powerset] at h1
        have h2 : 2 ^ S.card ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hS
        exact_mod_cast h1.trans h2
      have e2 : (E S - ∑ V ∈ Fs, urs E V * E (S \ V)) - (E' S - ∑ V ∈ Fs, urs E' V * E' (S \ V)) =
          (E S - E' S) - ∑ V ∈ Fs, (urs E V * E (S \ V) - urs E' V * E' (S \ V)) := by
        rw [Finset.sum_sub_distrib]; ring
      have hX : 0 ≤ uL m M * δ * M + uS m M * δ :=
        add_nonneg (mul_nonneg (mul_nonneg (uL_nonneg _ _ hM0) hδ0) hM0)
          (mul_nonneg (uS_nonneg _ _ hM0) hδ0)
      rw [e2]
      calc ‖(E S - E' S) - ∑ V ∈ Fs, (urs E V * E (S \ V) - urs E' V * E' (S \ V))‖
          ≤ ‖E S - E' S‖ + ∑ V ∈ Fs, ‖urs E V * E (S \ V) - urs E' V * E' (S \ V)‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ δ + ∑ V ∈ Fs, (uL m M * δ * M + uS m M * δ) :=
            add_le_add (hδ S subset_rfl) (Finset.sum_le_sum hterm)
        _ = δ + Fs.card * (uL m M * δ * M + uS m M * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ + 2 ^ (m + 1) * (uL m M * δ * M + uS m M * δ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hX)
        _ = uL (m + 1) M * δ := by simp only [uL]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      subst hSn; simp only [urs_empty, sub_zero, norm_zero]
      exact mul_nonneg (uL_nonneg _ _ hM0) hδ0
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem _root_.solution :
    ∀ {α : Type*} [LinearOrder α] (m : ℕ) (M : ℝ) (hM : 1 ≤ M) (E E' : Finset α → ℂ) (S : Finset α) (hS : S.card ≤ m)
    (hE : ∀ U ⊆ S, ‖E U‖ ≤ M) (hE' : ∀ U ⊆ S, ‖E' U‖ ≤ M) (δ : ℝ)
    (hδ : ∀ U ⊆ S, ‖E U - E' U‖ ≤ δ),
    ‖urs E S - urs E' S‖ ≤ uL m M * δ :=
  @LindbladStructLearn.Urs.urs_lip
end LindbladStructLearn.Urs
