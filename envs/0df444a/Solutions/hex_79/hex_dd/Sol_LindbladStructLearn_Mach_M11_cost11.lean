-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.cost11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:07:37.657473+00:00
-- url     : https://prove2.me/submissions/8af85bbb-d35c-4c1f-852f-8d78ecdcd102

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_33.hex_a1.Thm_LindbladStructLearn_Mach_B_cost_main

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
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_eq (k n : ℕ) : Kc k n = (k + 1) * n ^ k * 16 ^ k := by
  unfold Kc
  rw [Finset.prod_range_succ', show 3 * k = k + 2 * k by ring, Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range k, rad k n (x + 1) = n ^ k := by
    have : ∀ x ∈ Finset.range k, rad k n (x + 1) = n := by
      intro x hx
      simp only [Finset.mem_range] at hx
      unfold rad; rw [if_neg (by omega), if_pos (by omega)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
  have h2 : ∏ x ∈ Finset.range (2 * k), rad k n (k + x + 1) = 16 ^ k := by
    have : ∀ x ∈ Finset.range (2 * k), rad k n (k + x + 1) = 4 := by
      intro x _
      unfold rad; rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range, pow_mul]
    norm_num
  rw [h1, h2]
  simp [rad]; ring
end LindbladStructLearn.Rec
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
lemma Kc_real (k n : ℕ) : (Kc k n : ℝ) = ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k := by
  rw [Kc_eq]; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma Kc_real' (k n : ℕ) : (Kc k n : ℝ) = ((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k := by
  rw [Kc_real]; ring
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
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma T11_spec {g ε : ℝ} (hε : 0 < ε) (hg : ε < g) :
    (∀ j < T11 g ε, (2 : ℝ) ^ j * ε < g) ∧ g ≤ (2 : ℝ) ^ (T11 g ε) * ε := by
  have hg0 : 0 < g := by linarith
  have hpos : 0 < g / ε := div_pos hg0 hε
  constructor
  · intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (g / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (g / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h2
    rw [lt_div_iff₀ hε] at h2; linarith
  · have h1 : Real.logb 2 (g / ε) ≤ (T11 g ε : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (g / ε) ≤ 2 ^ (T11 g ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h2
    rw [div_le_iff₀ hε] at h2; linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma T11_pos {g ε : ℝ} (hε : 0 < ε) (hg : ε < g) : 1 ≤ T11 g ε := by
  by_contra hc
  have h0 : T11 g ε = 0 := by omega
  have := (T11_spec hε hg).2
  rw [h0] at this; simp at this; linarith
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1
lemma c11_arith (X P T A G ℓ Λ c16 U B1 Q : ℝ)
    (hX : X ≤ P + 251 + 20 * T + B1 * A + 100 * c16 * A + T * (U * (c16 * A + 1) + 3))
    (hP : P ≤ Q * (A * G * ℓ * Λ) + 1) (hT0 : 0 ≤ T) (hT : T ≤ 2 * ℓ) (hA : 1 ≤ A) (hG : 1 ≤ G)
    (hℓ : 1 ≤ ℓ) (hΛ : 1 / 2 ≤ Λ) (hQ : 0 ≤ Q) (hc : 0 ≤ c16) (hU : 0 ≤ U) (hB : 0 ≤ B1) :
    X ≤ (Q + 700 + 2 * B1 + 200 * c16 + 4 * U * c16 + 4 * U) * (1 + A * G * ℓ * Λ) := by
  set Y := A * G * ℓ * Λ with hY
  have hGℓ : 1 ≤ G * ℓ := by nlinarith
  have hAGℓ : A ≤ A * G * ℓ := by
    have := mul_le_mul_of_nonneg_left hGℓ (by linarith : (0 : ℝ) ≤ A)
    nlinarith
  have hAGℓ' : ℓ ≤ A * G * ℓ := by
    have h1 : 1 ≤ A * G := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ ℓ)
    nlinarith
  have hY2 : A * G * ℓ ≤ 2 * Y := by
    have h0 : 0 ≤ A * G * ℓ := by positivity
    have := mul_le_mul_of_nonneg_left hΛ h0
    rw [hY]; nlinarith
  have hY1 : 1 / 2 ≤ Y := by linarith
  have hA2 : A ≤ 2 * Y := by linarith
  have hT4 : T ≤ 4 * Y := by linarith
  have hTA : T * A ≤ 4 * Y := by
    have h1 : T * A ≤ 2 * ℓ * A := mul_le_mul_of_nonneg_right hT (by linarith)
    have h2 : 2 * ℓ * A = 2 * (ℓ * A) := by ring
    have h3 : ℓ * A ≤ A * G * ℓ := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ G by exact hG) (by positivity : (0 : ℝ) ≤ ℓ * A)
      nlinarith
    linarith
  have e : T * (U * (c16 * A + 1) + 3) = U * c16 * (T * A) + (U + 3) * T := by ring
  rw [e] at hX
  have b1 : U * c16 * (T * A) ≤ U * c16 * (4 * Y) := mul_le_mul_of_nonneg_left hTA (by positivity)
  have b2 : (U + 3) * T ≤ (U + 3) * (4 * Y) := mul_le_mul_of_nonneg_left hT4 (by positivity)
  have b3 : B1 * A ≤ B1 * (2 * Y) := mul_le_mul_of_nonneg_left hA2 hB
  have b4 : 100 * c16 * A ≤ 100 * c16 * (2 * Y) := mul_le_mul_of_nonneg_left hA2 (by positivity)
  have hC0 : 0 ≤ Q + 700 + 2 * B1 + 200 * c16 + 4 * U * c16 + 4 * U := by positivity
  have hfin : X ≤ (Q + 700 + 2 * B1 + 200 * c16 + 4 * U * c16 + 4 * U) * Y := by nlinarith
  have : (Q + 700 + 2 * B1 + 200 * c16 + 4 * U * c16 + 4 * U) * Y ≤
      (Q + 700 + 2 * B1 + 200 * c16 + 4 * U * c16 + 4 * U) * (1 + Y) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1
lemma T11_le (g ε : ℝ) (hε : 0 < ε) (hεg : ε < g) :
    (T11 g ε : ℝ) ≤ 2 * (1 + Real.log (g / ε)) := by
  have hL : 0 ≤ Real.log (g / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hb : 0 ≤ Real.logb 2 (g / ε) := by unfold Real.logb; positivity
  have h1 : (T11 g ε : ℝ) < Real.logb 2 (g / ε) + 1 := Nat.ceil_lt_add_one hb
  have h2 : Real.logb 2 (g / ε) ≤ 2 * Real.log (g / ε) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1
lemma two_pow_T11 (g ε : ℝ) (hε : 0 < ε) (hεg : ε < g) : (2 : ℝ) ^ T11 g ε * ε < 2 * g := by
  have hT1 := T11_pos hε hεg
  obtain ⟨j, hj⟩ : ∃ j, T11 g ε = j + 1 := ⟨T11 g ε - 1, by omega⟩
  have := (T11_spec hε hεg).1 j (by omega)
  rw [hj, pow_succ]
  nlinarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1
set_option maxHeartbeats 4000000 in
theorem cost11 (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g ε δ : ℝ, ∀ d : ℕ, 1 ≤ d → 0 < ε → ε < g →
    0 < δ → δ < 1 → ∀ h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr) ∧
      Ntot11 k n d g ε δ Cr ≤ ⌈C * (1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * (1 + max 0 (Real.log (g / ε))) *
        Real.log (2 * n * (1 + max 0 (Real.log (g / ε))) / δ))⌉₊ := by
  obtain ⟨Ck, hCk, hcost⟩ := cost_main k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hC1 := one_le_C1K11 hk
  set c16 : ℝ := ((k : ℝ) + 1) * 16 ^ k with hc16
  set U : ℝ := 100000 * ((k : ℝ) + 1) ^ 2 * 8 ^ (k + 1) with hU
  set B1 : ℝ := 1000 * ((k : ℝ) + 1) * (k + 11) with hB1
  set Q : ℝ := 16 * Ck * C1K11 k ^ 2 with hQ
  have hc16p : 0 ≤ c16 := by positivity
  have hUp : 0 ≤ U := by positivity
  have hB1p : 0 ≤ B1 := by positivity
  have hQp : 0 ≤ Q := by positivity
  set C : ℝ := Q + 700 + 2 * B1 + 200 * c16 + 4 * U * c16 + 4 * U with hC
  refine ⟨C, by rw [hC]; nlinarith, ?_⟩
  intro n hn g ε δ d hd hε hεg hδ hδ1 h
  have hg : 0 < g := by linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := c0K11 k / g with htdef
  set η : ℝ := eta11 k g ε d with hηdef
  set T := T11 g ε with hTdef
  have htηe : t * η = (1 / 2) ^ T / (d * C1K11 k) := teta11 hk g ε hg d hd
  have htη : 0 < t * η := by rw [htηe]; positivity
  have htη1 : t * η ≤ 1 := by
    rw [htηe, div_le_one (by positivity)]
    have : (1 / 2 : ℝ) ^ T ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  obtain ⟨Cr, hCr, -, hP⟩ := hcost n hn t η δ htη htη1 hδ hδ1 T h
  refine ⟨Cr, hCr, ?_⟩
  have hPr := Nat.cast_le (α := ℝ) |>.mpr hP
  
  have hT1 : 1 ≤ T := T11_pos hε hεg
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  set L : ℝ := Real.log (g / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hmax : max 0 L = L := max_eq_right hL0
  set ℓ : ℝ := 1 + L with hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hTle : (T : ℝ) ≤ 2 * ℓ := T11_le g ε hε hεg
  set Λ : ℝ := Real.log (2 * n * ℓ / δ) with hΛ
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hΛ2 : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]
    nlinarith
  
  have hlogT : Real.log (2 * n * max (T : ℝ) 1 / δ) ≤ 2 * Λ := by
    rw [max_eq_left hT1']
    have h1 : Real.log (2 * n * T / δ) ≤ Real.log (2 * (2 * n * ℓ / δ)) := by
      apply Real.log_le_log (by positivity)
      rw [show 2 * (2 * (n : ℝ) * ℓ / δ) = 2 * n * (2 * ℓ) / δ by ring]
      gcongr
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith
  
  set G : ℝ := (g * d / ε) ^ 2 with hG
  have hinv : 1 / (t * η) ^ 2 ≤ 4 * C1K11 k ^ 2 * G := by
    have h2T := two_pow_T11 g ε hε hεg
    have hlow : ε / (2 * g * d * C1K11 k) ≤ t * η := by
      rw [htηe, div_le_div_iff₀ (by positivity) (by positivity)]
      have e2 : ((1 : ℝ) / 2) ^ T * 2 ^ T = 1 := by rw [← mul_pow]; norm_num
      have h3 : ε ≤ (1 / 2 : ℝ) ^ T * (2 * g) := by
        have := mul_le_mul_of_nonneg_left h2T.le (by positivity : (0 : ℝ) ≤ (1 / 2) ^ T)
        nlinarith
      have hdc : (0 : ℝ) ≤ d * C1K11 k := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 hdc]
    have hpos : 0 < ε / (2 * g * d * C1K11 k) := by positivity
    have hsq : (ε / (2 * g * d * C1K11 k)) ^ 2 ≤ (t * η) ^ 2 := pow_le_pow_left₀ hpos.le hlow 2
    calc 1 / (t * η) ^ 2 ≤ 1 / (ε / (2 * g * d * C1K11 k)) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hsq
      _ = 4 * C1K11 k ^ 2 * G := by rw [hG]; field_simp; ring
  have hG1 : 1 ≤ G := by
    rw [hG]
    have : 1 ≤ g * d / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    nlinarith
  
  set A : ℝ := (n : ℝ) ^ k with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hn'
  have hB55 : (⌈Ck * (n : ℝ) ^ k * max (T : ℝ) 1 / (t * η) ^ 2 * Real.log (2 * n * max (T : ℝ) 1 / δ)⌉₊ : ℝ) ≤
      Q * (A * G * ℓ * Λ) + 1 := by
    have hlogn : 0 ≤ Real.log (2 * n * max (T : ℝ) 1 / δ) := by
      apply Real.log_nonneg; rw [max_eq_left hT1', le_div_iff₀ hδ]; nlinarith
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [max_eq_left hT1', show Ck * (n : ℝ) ^ k * T / (t * η) ^ 2 = Ck * A * T * (1 / (t * η) ^ 2) by
      rw [hA]; ring]
    rw [← max_eq_left hT1'] at hlogn ⊢
    rw [max_eq_left hT1'] at hlogn hlogT ⊢
    have hΛ0 : 0 ≤ Λ := by linarith
    have s1 : Ck * A * T * (1 / (t * η) ^ 2) * Real.log (2 * n * T / δ) ≤
        Ck * A * (2 * ℓ) * (4 * C1K11 k ^ 2 * G) * (2 * Λ) := by
      have hCA : 0 ≤ Ck * A := by positivity
      have hinv0 : 0 ≤ 1 / (t * η) ^ 2 := by positivity
      gcongr
      rwa [max_eq_left hT1'] at hlogn
    have e : Ck * A * (2 * ℓ) * (4 * C1K11 k ^ 2 * G) * (2 * Λ) = Q * (A * G * ℓ * Λ) := by rw [hQ]; ring
    linarith
  
  have hKc : (Kc k n : ℝ) = c16 * A := by rw [Kc_real']
  have hnA : (n : ℝ) ≤ A := by
    rw [hA]
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ hn' hk
  have hNt : (Ntot11 k n d g ε δ Cr : ℝ) ≤ (phase1Cost k n t η δ + T * Cr : ℕ) + 251 + 20 * T +
      B1 * A + 100 * c16 * A + T * (U * (c16 * A + 1) + 3) := by
    unfold Ntot11 initCost11 Br11 updCost11
    push_cast
    rw [hKc]
    have h1 : 1000 * ((k : ℝ) + 1) * (n + k + 10) ≤ B1 * A := by
      rw [hB1]
      have : (n : ℝ) + k + 10 ≤ (k + 11) * A := by nlinarith
      have hk0 : (0 : ℝ) ≤ 1000 * ((k : ℝ) + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hk0]
    rw [← hTdef, ← htdef, ← hηdef]
    have e : 100000 * ((k : ℝ) + 1) ^ 2 * 8 ^ (k + 1) * (c16 * A + 1) = U * (c16 * A + 1) := by rw [hU]
    nlinarith
  have hP' : ((phase1Cost k n t η δ + T * Cr : ℕ) : ℝ) ≤ Q * (A * G * ℓ * Λ) + 1 :=
    hPr.trans hB55
  have hfin : (Ntot11 k n d g ε δ Cr : ℝ) ≤ C * (1 + A * G * ℓ * Λ) := by
    rw [hC]
    exact c11_arith _ _ _ _ _ _ _ _ _ _ _ hNt hP' (by positivity) hTle hA1 hG1 hℓ1 (by linarith) hQp hc16p hUp
      hB1p
  rw [hmax]
  have hZe : C * (1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * (1 + L) * Real.log (2 * n * (1 + L) / δ)) =
      C * (1 + A * G * ℓ * Λ) := by
    rw [hΛ, hℓ, hA, hG]
  rw [hZe]
  exact_mod_cast hfin.trans (Nat.le_ceil _)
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
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Mach.A1
theorem _root_.solution :
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g ε δ : ℝ, ∀ d : ℕ, 1 ≤ d → 0 < ε → ε < g →
    0 < δ → δ < 1 → ∀ h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr) ∧
      Ntot11 k n d g ε δ Cr ≤ ⌈C * (1 + (n : ℝ) ^ k * (g * d / ε) ^ 2 * (1 + max 0 (Real.log (g / ε))) *
        Real.log (2 * n * (1 + max 0 (Real.log (g / ε))) / δ))⌉₊ :=
  @LindbladStructLearn.Mach.M11.cost11
end LindbladStructLearn.Mach.M11
