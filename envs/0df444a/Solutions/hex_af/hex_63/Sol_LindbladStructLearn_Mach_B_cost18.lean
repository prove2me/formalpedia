-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.cost18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:28:11.569175+00:00
-- url     : https://prove2.me/submissions/4241688e-ea58-45d6-bf92-865538c71328

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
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
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LEAF_eq (k l m : ℕ) : LEAFcost k l m = LF k l (2 ^ l) m := rfl
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LF_le (k l N m V : ℕ) (hk : k ≤ V) (hl : l ≤ V) (hN : N ≤ V) (hm : m ≤ V) (hV : 1 ≤ V) :
    LF k l N m ≤ 847 * V ^ 4 := by
  have h1 : LF k l N m ≤ LF V V V V := by unfold LF TMcost; gcongr
  have h2 : LF V V V V ≤ 847 * V ^ 4 := by
    have a2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a1 : V ≤ V ^ 4 := by simpa using Nat.pow_le_pow_right (show 0 < V by omega) (show 1 ≤ 4 by norm_num)
    have a0 : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
    unfold LF TMcost
    nlinarith
  omega
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma NEWL_le (k d m V : ℕ) (hk : k ≤ V) (hd : d ≤ V) (hm : m ≤ V) (hV : 1 ≤ V) :
    NEWLc k d m ≤ 126 * V ^ 5 := by
  have h1 : NEWLc k d m ≤ NEWLc V V V := by unfold NEWLc capB; gcongr
  have h2 : NEWLc V V V ≤ 126 * V ^ 5 := by
    have a4 : V ^ 4 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a2 : V ^ 2 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : V ^ 3 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a1 : V ≤ V ^ 5 := by simpa using Nat.pow_le_pow_right (show 0 < V by omega) (show 1 ≤ 5 by norm_num)
    have a0 : 1 ≤ V ^ 5 := Nat.one_le_pow _ _ (by omega)
    unfold NEWLc capB
    nlinarith
  omega
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma frame_le (k d m V : ℕ) (hk : k ≤ V) (hd : d ≤ V) (hm : m ≤ V) (hV : 1 ≤ V) :
    frameS k d m ≤ 10 * V ^ 5 := by
  have h1 : frameS k d m ≤ frameS V V V := by unfold frameS capB; gcongr
  have h2 : frameS V V V ≤ 10 * V ^ 5 := by
    have a2 : V ^ 2 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : V ^ 3 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a1 : V ≤ V ^ 5 := by simpa using Nat.pow_le_pow_right (show 0 < V by omega) (show 1 ≤ 5 by norm_num)
    have a0 : 1 ≤ V ^ 5 := Nat.one_le_pow _ _ (by omega)
    unfold frameS capB
    nlinarith
  omega
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma V_facts (k d m : ℕ) :
    k ≤ (k + 1) * (d + 1) * 2 ^ m ∧ d ≤ (k + 1) * (d + 1) * 2 ^ m ∧ m ≤ (k + 1) * (d + 1) * 2 ^ m ∧
      2 ^ m ≤ (k + 1) * (d + 1) * 2 ^ m ∧ 1 ≤ (k + 1) * (d + 1) * 2 ^ m := by
  have hN : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmN : m < 2 ^ m := Nat.lt_two_pow_self
  have hkd : 1 ≤ (k + 1) * (d + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : k + 1 ≤ (k + 1) * (d + 1) * 2 ^ m := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have e2 : d + 1 ≤ (k + 1) * (d + 1) * 2 ^ m := by
    rw [mul_comm (k + 1), mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have e3 : 2 ^ m ≤ (k + 1) * (d + 1) * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, by omega, by omega, e3, by omega⟩
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma DFS_le (k d m : ℕ) :
    DFScost k d m ≤ 3000 * (k + 1) ^ 5 * (d + 1) ^ 5 * (96 * (k * d + 2)) ^ m := by
  obtain ⟨hk, hd, hm, hN, hV⟩ := V_facts k d m
  set V := (k + 1) * (d + 1) * 2 ^ m with hVdef
  have hL := LF_le k m (2 ^ m) m V hk hm hN hm hV
  rw [← LEAF_eq] at hL
  have hNL := NEWL_le k d m V hk hd hm hV
  have hF := frame_le k d m V hk hd hm hV
  have a1 : V ≤ V ^ 5 := by simpa using Nat.pow_le_pow_right (show 0 < V by omega) (show 1 ≤ 5 by norm_num)
  have a4 : V ^ 4 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a0 : 1 ≤ V ^ 5 := Nat.one_le_pow _ _ (by omega)
  set G := (3 * (k * d + 2)) ^ m with hG
  have hG1 : 1 ≤ G := Nat.one_le_pow _ _ (by positivity)
  have hQ : LEAFcost k m m + 7 * m + NEWLc k d m + 14 * frameS k d m + 100 ≤ 1250 * V ^ 5 := by omega
  have hQG := Nat.mul_le_mul_left G hQ
  have hA : NEWLc k d m + 14 * frameS k d m + 100 ≤ 400 * V ^ 5 := by omega
  have hGV : V ^ 5 ≤ G * V ^ 5 := Nat.le_mul_of_pos_left _ (by omega)
  have key : DFScost k d m ≤ 3000 * (G * V ^ 5) := by
    unfold DFScost
    rw [← hG]
    nlinarith
  have e1 : (2 ^ m) ^ 5 = 32 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (96 * (k * d + 2)) ^ m = 32 ^ m * (3 * (k * d + 2)) ^ m := by rw [← mul_pow]; congr 1; ring
  have e : G * V ^ 5 = (k + 1) ^ 5 * (d + 1) ^ 5 * (96 * (k * d + 2)) ^ m := by
    rw [hG, hVdef, mul_pow ((k + 1) * (d + 1)) (2 ^ m) 5, e1, e2]
    ring
  rw [e] at key
  linarith
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PARAM_le (k n K d : ℕ) (β ε : ℝ) :
    PARAMcost k n K d β ε ≤ 7 * (T13 ε + 1) + 500 * (k + 1) ^ 3 * (d + 1) ^ 3 * 8 ^ mOf k d β ε := by
  have e : PARAMcost k n K d β ε = 7 * (T13 ε + 1) + PQ k d (mOf k d β ε) (2 ^ mOf k d β ε) := by
    simp only [PARAMcost, PQ]; ring
  rw [e]
  generalize mOf k d β ε = m
  obtain ⟨hk, hd, hm, hN, hV⟩ := V_facts k d m
  set V := (k + 1) * (d + 1) * 2 ^ m with hVdef
  have h1 : PQ k d m (2 ^ m) ≤ PQ V V V V := by unfold PQ; gcongr
  have h2 : PQ V V V V ≤ 500 * V ^ 3 := by
    have a2 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a1 : V ≤ V ^ 3 := by simpa using Nat.pow_le_pow_right (show 0 < V by omega) (show 1 ≤ 3 by norm_num)
    have a0 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ (by omega)
    unfold PQ
    nlinarith
  have e2 : V ^ 3 = (k + 1) ^ 3 * (d + 1) ^ 3 * 8 ^ m := by
    rw [hVdef, mul_pow, mul_pow, ← pow_mul, show m * 3 = 3 * m by ring, pow_mul]; norm_num
  have : 500 * V ^ 3 = 500 * (k + 1) ^ 3 * (d + 1) ^ 3 * 8 ^ m := by rw [e2]; ring
  omega
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma Rt18_ge (k d : ℕ) (β : ℝ) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) :
    200 * (((k * d : ℕ) : ℝ) + 2) ≤ Rt18 k d β := by
  have he : (400 : ℝ) ≤ Real.exp 6 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (400 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h.le 6
  have hDe : 2 * (k : ℝ) * d + 1 = 2 * (((k * d : ℕ) : ℝ)) + 1 := by push_cast; ring
  rw [hDe] at hβ1
  set D : ℝ := ((k * d : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hp : (1 : ℝ) ≤ 2 * D + 1 := by linarith
  have h8 : (2 * D + 1) ^ 2 ≤ (2 * D + 1) ^ 8 := pow_le_pow_right₀ hp (by norm_num)
  have hsq : (D + 2) ^ 2 ≤ 4 * (2 * D + 1) ^ 2 := by nlinarith
  have hden : 0 < 1000 * Real.exp 6 * (2 * D + 1) ^ 8 := by positivity
  have hb : β * (1000 * Real.exp 6 * (2 * D + 1) ^ 8) ≤ 1 := by
    rw [le_div_iff₀ hden] at hβ1; linarith
  have hc : 3200 * (D + 2) ^ 2 ≤ 1000 * Real.exp 6 * (2 * D + 1) ^ 8 := by
    have : (0 : ℝ) ≤ (2 * D + 1) ^ 8 := by positivity
    nlinarith
  have hc2 := mul_le_mul_of_nonneg_left hc hβ.le
  unfold Rt18 rho18
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma rho18_le (k d : ℕ) : rho18 k d ≤ 1 / 16 := by
  unfold rho18
  have : (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma mOf_ex (k d : ℕ) (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hR : 1 < Rt18 k d β) :
    ∃ m, 1 ≤ m ∧ vT18 k d β m ≤ β * ε / 40 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8800 * (((k * d : ℕ) : ℝ) + 1) * rho18 k d / (β * ε)) hR
  refine ⟨n + 1, by omega, ?_⟩
  have hRp : 0 < Rt18 k d β := by linarith
  have h1 : Rt18 k d β ^ n ≤ Rt18 k d β ^ (n + 1) := pow_le_pow_right₀ hR.le (by omega)
  have hρ : 0 < rho18 k d := by unfold rho18; positivity
  have hD : (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) := by positivity
  unfold vT18
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hβ hε))]
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma mOf_spec (k d : ℕ) (β ε : ℝ) (hex : ∃ m, 1 ≤ m ∧ vT18 k d β m ≤ β * ε / 40) :
    (1 ≤ mOf k d β ε ∧ vT18 k d β (mOf k d β ε) ≤ β * ε / 40) ∧
      ∀ j < mOf k d β ε, ¬ (1 ≤ j ∧ vT18 k d β j ≤ β * ε / 40) := by
  unfold mOf; rw [dif_pos hex]; exact ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma mOf_pow (k d : ℕ) (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hR : 1 < Rt18 k d β) (c : ℝ) (hc : 1 ≤ c)
    (hcR : c ≤ Rt18 k d β) :
    c ^ mOf k d β ε ≤ c * (1 + 550 * (((k * d : ℕ) : ℝ) + 1) / (β * ε)) := by
  have hex := mOf_ex k d β ε hβ hε hR
  obtain ⟨⟨h1, -⟩, hmin⟩ := mOf_spec k d β ε hex
  have hX : 0 ≤ 550 * (((k * d : ℕ) : ℝ) + 1) / (β * ε) := by positivity
  set m := mOf k d β ε
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · have : m = 1 := by omega
    rw [this, pow_one]; nlinarith
  · have hv : ¬ vT18 k d β (m - 1) ≤ β * ε / 40 := fun hv => hmin (m - 1) (by omega) ⟨by omega, hv⟩
    push_neg at hv
    have hRp : 0 < Rt18 k d β := by linarith
    have hρ := rho18_le k d
    have hD : (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) := by positivity
    unfold vT18 at hv
    rw [lt_div_iff₀ (pow_pos hRp _)] at hv
    have hP : Rt18 k d β ^ (m - 1) ≤ 550 * (((k * d : ℕ) : ℝ) + 1) / (β * ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hρ (show (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) + 1 by linarith)]
    have hcp : c ^ (m - 1) ≤ Rt18 k d β ^ (m - 1) := pow_le_pow_left₀ (by linarith) hcR _
    calc c ^ m = c * c ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ c * (550 * (((k * d : ℕ) : ℝ) + 1) / (β * ε)) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
end LindbladStructLearn.Mach.B.C18cost
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
open C18cost
lemma T18_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : (T13 ε : ℝ) ≤ 2 / ε := by
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hb : 0 ≤ Real.logb 2 (1 / ε) := by unfold Real.logb; positivity
  have h1 : (T13 ε : ℝ) < Real.logb 2 (1 / ε) + 1 := Nat.ceil_lt_add_one hb
  have h2 : Real.logb 2 (1 / ε) ≤ 2 * Real.log (1 / ε) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : Real.log (1 / ε) ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : 2 / ε = 2 * (1 / ε) := by ring
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
open C18cost
set_option maxHeartbeats 4000000 in
theorem cost18 (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, ∀ β ε δ : ℝ, 0 < β →
    β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8) → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    (Ntot18 k n d β ε δ : ℝ) ≤ C * (1 + (n : ℝ) ^ k * (1 + d : ℝ) ^ a * Real.log (2 * n / δ) / (β * ε) ^ 2) := by
  obtain ⟨Ck, hCk, hcm⟩ := cost_main k hk
  set q : ℝ := (k : ℝ) + 1 with hq
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  set κ : ℝ := q * 16 ^ k with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; exact one_le_mul_of_one_le_of_one_le hq1 h16
  set c1 : ℝ := Ck * 25 * 16 ^ k with hc1
  have hc1p : 0 ≤ c1 := by positivity
  set c3 : ℝ := κ * (52 + 15 * q) with hc3
  have hc3p : 0 ≤ c3 := by positivity
  set c4 : ℝ := 21 + 2204000 * q ^ 4 with hc4
  have hc4p : 0 ≤ c4 := by positivity
  set cD : ℝ := 3000 * 192 * 551 * q ^ 7 with hcD
  have hcDp : 0 ≤ cD := by positivity
  set c5 : ℝ := 2 * κ * (344 + 30 * q + cD) with hc5
  have hc5p : 0 ≤ c5 := by positivity
  refine ⟨100 + c1 + 2 * (c3 + c4 + c5), by linarith, 7, ?_⟩
  intro n hn d β ε δ hβ hβ1 hε hε1 hδ hδ1
  
  have hR := Rt18_ge k d β hβ hβ1
  have hβle : β ≤ 1 := by
    have h6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
    have hp00 : (0 : ℝ) ≤ 2 * (k : ℝ) * d := by positivity
    have hp0 : (1 : ℝ) ≤ 2 * (k : ℝ) * d + 1 := by linarith
    have hp : (1 : ℝ) ≤ (2 * (k : ℝ) * d + 1) ^ 8 := one_le_pow₀ hp0
    have hden : 1 ≤ 1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8 := by
      have := one_le_mul_of_one_le_of_one_le h6 hp
      linarith only [this]
    calc β ≤ _ := hβ1
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hden
  set D : ℝ := ((k * d : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hRt : 1 < Rt18 k d β := by linarith
  set P : ℝ := β * ε with hP
  have hP0 : 0 < P := mul_pos hβ hε
  have hPε : P ≤ ε := by rw [hP]; exact mul_le_of_le_one_left hε.le hβle
  have hP1 : P ≤ 1 := by linarith
  set E : ℝ := 1 / P with hE
  have hE1 : 1 ≤ E := by rw [hE, le_div_iff₀ hP0]; linarith
  have hEε : 1 / ε ≤ E := by rw [hE]; exact one_div_le_one_div_of_le hP0 hPε
  have hE0 : 0 ≤ E := by linarith
  set W : ℝ := (n : ℝ) ^ k with hW
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW1 : 1 ≤ W := one_le_pow₀ hn1
  have hnW : (n : ℝ) ≤ W := le_self_pow₀ hn1 (by omega)
  set A : ℝ := 1 + (d : ℝ) with hA
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hL2 : 1 / 2 ≤ Real.log (2 * n / δ) := by
    have h2 : 2 ≤ 2 * (n : ℝ) / δ := by rw [le_div_iff₀ hδ]; linarith
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9; linarith
  set L : ℝ := Real.log (2 * n / δ) with hL
  set Z : ℝ := W * A ^ 7 * E ^ 2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hZY : Z ≤ 2 * (Z * L) := by
    have := mul_le_mul_of_nonneg_left hL2 hZ0
    linarith only [this]
  have hA7 : 1 ≤ A ^ 7 := one_le_pow₀ hA1
  have hE2 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by norm_num)
  have hA4 : A ^ 4 ≤ A ^ 7 := pow_le_pow_right₀ hA1 (by norm_num)
  have hWZ : W ≤ Z := by
    have : 1 ≤ A ^ 7 * E ^ 2 := one_le_mul_of_one_le_of_one_le hA7 (one_le_pow₀ hE1)
    calc W = W * 1 := by ring
      _ ≤ W * (A ^ 7 * E ^ 2) := by gcongr
      _ = Z := by rw [hZ]; ring
  have hA4Z : A ^ 4 * E ≤ Z := by
    calc A ^ 4 * E ≤ A ^ 7 * E ^ 2 := mul_le_mul hA4 hE2 hE0 (by positivity)
      _ ≤ W * (A ^ 7 * E ^ 2) := le_mul_of_one_le_left (by positivity) hW1
      _ = Z := by rw [hZ]; ring
  have hA7Z : A ^ 7 * E * E ≤ Z := by
    calc A ^ 7 * E * E = 1 * (A ^ 7 * E ^ 2) := by ring
      _ ≤ W * (A ^ 7 * E ^ 2) := by gcongr
      _ = Z := by rw [hZ]; ring
  have hEZ : E ≤ Z := by
    have : E ≤ A ^ 4 * E := le_mul_of_one_le_left hE0 (one_le_pow₀ hA1)
    linarith
  
  have htη : 0 < β * (ε / (5 * 4 ^ k)) := by positivity
  have htη1 : β * (ε / (5 * 4 ^ k)) ≤ 1 := by
    have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have hx1 : ε / (5 * 4 ^ k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hx0 : 0 ≤ ε / (5 * 4 ^ k) := by positivity
    exact mul_le_one₀ hβle hx0 hx1
  obtain ⟨Cr, -, -, hph⟩ := hcm n hn β (ε / (5 * 4 ^ k)) δ htη htη1 hδ hδ1 0 htη
  have hph' : (phase1Cost k n β (ε / (5 * 4 ^ k)) δ : ℝ) ≤ c1 * (Z * L) + 1 := by
    simp only [Nat.cast_zero, zero_mul, add_zero, max_eq_right (zero_le_one' ℝ), mul_one] at hph
    have e : Ck * (n : ℝ) ^ k / (β * (ε / (5 * 4 ^ k))) ^ 2 * Real.log (2 * n / δ) =
        c1 * (W * E ^ 2 * L) := by
      have h16' : (16 : ℝ) ^ k = (4 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hc1, hW, hE, hP, hL, h16']; field_simp <;> ring
    have hL0 : 0 ≤ L := by linarith
    have hx0 : 0 ≤ c1 * (W * E ^ 2 * L) := by positivity
    rw [e] at hph
    have hc := Nat.ceil_lt_add_one hx0
    have hcast : (phase1Cost k n β (ε / (5 * 4 ^ k)) δ : ℝ) ≤ (⌈c1 * (W * E ^ 2 * L)⌉₊ : ℝ) := by
      exact_mod_cast hph
    have hWE : W * E ^ 2 * L ≤ Z * L := by
      have : W * E ^ 2 ≤ Z := by
        calc W * E ^ 2 = W * E ^ 2 * 1 := by ring
          _ ≤ W * E ^ 2 * A ^ 7 := by gcongr
          _ = Z := by rw [hZ]; ring
      have : 0 ≤ L := by linarith
      gcongr
    linarith only [hcast, hc, mul_le_mul_of_nonneg_left hWE hc1p]
  
  have hT : (T13 ε : ℝ) ≤ 2 * E := by
    have := T18_le ε hε hε1
    have e : 2 / ε = 2 * (1 / ε) := by ring
    linarith
  have hT0 : (0 : ℝ) ≤ T13 ε := by positivity
  have hDq : D + 1 ≤ q * A := by rw [hD, hq, hA]; push_cast; linarith only [hk0, hd0]
  have hX : 1 + 550 * (D + 1) / P ≤ 551 * (q * A * E) := by
    have e : 550 * (D + 1) / P = 550 * (D + 1) * E := by rw [hE]; ring
    have h1 : 1 ≤ q * A * E :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 hA1) hE1
    rw [e]; linarith only [mul_le_mul_of_nonneg_right hDq hE0, h1]
  have h8 : (8 : ℝ) ^ (mOf k d β ε) ≤ 8 * (1 + 550 * (D + 1) / P) :=
    mOf_pow k d β ε hβ hε hRt 8 (by norm_num) (by linarith)
  have h96 : (96 * (D + 2)) ^ (mOf k d β ε) ≤ 96 * (D + 2) * (1 + 550 * (D + 1) / P) :=
    mOf_pow k d β ε hβ hε hRt (96 * (D + 2)) (by linarith) (by linarith)
  
  have hDFS : (DFScost k d (mOf k d β ε) : ℝ) ≤ cD * (A ^ 7 * E) := by
    have hc : (DFScost k d (mOf k d β ε) : ℝ) ≤ 3000 * q ^ 5 * A ^ 5 * (96 * (D + 2)) ^ (mOf k d β ε) := by
      calc (DFScost k d (mOf k d β ε) : ℝ)
          ≤ ((3000 * (k + 1) ^ 5 * (d + 1) ^ 5 * (96 * (k * d + 2)) ^ mOf k d β ε : ℕ) : ℝ) := by
            exact_mod_cast DFS_le k d (mOf k d β ε)
        _ = _ := by rw [hq, hA, hD]; push_cast; ring
    have hq0 : 0 ≤ q * A * E := by positivity
    calc _ ≤ 3000 * q ^ 5 * A ^ 5 * (96 * (D + 2)) ^ (mOf k d β ε) := hc
      _ ≤ 3000 * q ^ 5 * A ^ 5 * (96 * (D + 2) * (551 * (q * A * E))) := by
          gcongr; exact h96.trans (by gcongr)
      _ ≤ 3000 * q ^ 5 * A ^ 5 * (96 * (2 * (q * A)) * (551 * (q * A * E))) := by
          gcongr; linarith
      _ = cD * (A ^ 7 * E) := by rw [hcD]; ring
  
  have hPAR : (PARAMcost k n (Kc k n) d β ε : ℝ) ≤ c4 * Z := by
    have hc : (PARAMcost k n (Kc k n) d β ε : ℝ) ≤
        7 * ((T13 ε : ℝ) + 1) + 500 * q ^ 3 * A ^ 3 * 8 ^ (mOf k d β ε) := by
      calc (PARAMcost k n (Kc k n) d β ε : ℝ)
          ≤ ((7 * (T13 ε + 1) + 500 * (k + 1) ^ 3 * (d + 1) ^ 3 * 8 ^ mOf k d β ε : ℕ) : ℝ) := by
            exact_mod_cast PARAM_le k n (Kc k n) d β ε
        _ = _ := by rw [hq, hA]; push_cast; ring
    have h8' : (8 : ℝ) ^ (mOf k d β ε) ≤ 8 * (551 * (q * A * E)) := h8.trans (by gcongr)
    have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq1
    have e1 : 500 * q ^ 3 * A ^ 3 * (8 * (551 * (q * A * E))) = 2204000 * q ^ 4 * (A ^ 4 * E) := by ring
    have h2 : 500 * q ^ 3 * A ^ 3 * 8 ^ (mOf k d β ε) ≤ 2204000 * q ^ 4 * (A ^ 4 * E) := by
      rw [← e1]; gcongr
    have h3 : 2204000 * q ^ 4 * (A ^ 4 * E) ≤ 2204000 * q ^ 4 * Z := by gcongr
    rw [hc4]; linarith only [hc, h2, h3, hT, hEZ, hE1, hZ0]
  
  have hK : (Kc k n : ℝ) = κ * W := by rw [Kc_real', hκ, hq, hW]
  have hK1 : 1 ≤ (Kc k n : ℝ) := by rw [hK]; exact one_le_mul_of_one_le_of_one_le hκ1 hW1
  have hnK : (n : ℝ) ≤ Kc k n := by rw [hK]; exact le_trans hnW (le_mul_of_one_le_left (by linarith) hκ1)
  have hB0 : 1 ≤ A ^ 7 * E := one_le_mul_of_one_le_of_one_le hA7 hE1
  have hBr : (Br18 n k d (mOf k d β ε) : ℝ) ≤ (Kc k n : ℝ) * ((344 + 30 * q + cD) * (A ^ 7 * E)) := by
    have h1 : (Br18 n k d (mOf k d β ε) : ℝ) ≤
        (Kc k n : ℝ) * (344 + 30 * (k : ℝ)) + (Kc k n : ℝ) * (DFScost k d (mOf k d β ε) : ℝ) := by
      unfold Br18 ROUNDcost updCost; push_cast; linarith only [hnK, hK1]
    have h2 : 344 + 30 * (k : ℝ) + (DFScost k d (mOf k d β ε) : ℝ) ≤ (344 + 30 * q + cD) * (A ^ 7 * E) := by
      have : 344 + 30 * (k : ℝ) ≤ (344 + 30 * q) * (A ^ 7 * E) := by
        linarith only [mul_le_mul_of_nonneg_left hB0 (show (0 : ℝ) ≤ 344 + 30 * q by positivity), hq]
      linarith only [this, hDFS]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ Kc k n by linarith)
    linarith only [h1, h3]
  have hTBr : ((T13 ε * Br18 n k d (mOf k d β ε) : ℕ) : ℝ) ≤ c5 * Z := by
    push_cast
    have hBr0 : (0 : ℝ) ≤ Br18 n k d (mOf k d β ε) := by positivity
    calc (T13 ε : ℝ) * Br18 n k d (mOf k d β ε)
        ≤ (2 * E) * ((Kc k n : ℝ) * ((344 + 30 * q + cD) * (A ^ 7 * E))) := mul_le_mul hT hBr hBr0 (by linarith)
      _ = c5 * Z := by rw [hK, hc5, hZ]; ring
  
  have hIZ : (initCost k (Kc k n) + ZINVcost (Kc k n) : ℝ) ≤ 30 + c3 * Z := by
    unfold initCost ZINVcost; push_cast
    have : (Kc k n : ℝ) * (52 + 15 * q) ≤ c3 * Z := by
      rw [hK, hc3]
      have : 0 ≤ κ * (52 + 15 * q) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hWZ this]
    rw [hq] at this; linarith only [this]
  
  have hN : (Ntot18 k n d β ε δ : ℝ) ≤ 53 + c1 * (Z * L) + (c3 + c4 + c5) * Z := by
    unfold Ntot18 Npost18; push_cast
    push_cast at hTBr
    linarith only [hph', hIZ, hPAR, hTBr]
  have hL0 : 0 ≤ L := by linarith
  have hZL : 0 ≤ Z * L := by positivity
  have hfin : (Ntot18 k n d β ε δ : ℝ) ≤ (100 + c1 + 2 * (c3 + c4 + c5)) * (1 + Z * L) := by
    have : (c3 + c4 + c5) * Z ≤ (c3 + c4 + c5) * (2 * (Z * L)) := by gcongr
    linarith only [hN, this, hZL, hc1p, hc3p, hc4p, hc5p]
  calc (Ntot18 k n d β ε δ : ℝ) ≤ (100 + c1 + 2 * (c3 + c4 + c5)) * (1 + Z * L) := hfin
    _ = _ := by rw [hZ, hE, hW, hA, hL, hP]; ring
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
open C18cost
theorem _root_.solution :
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, ∀ β ε δ : ℝ, 0 < β →
    β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8) → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    (Ntot18 k n d β ε δ : ℝ) ≤ C * (1 + (n : ℝ) ^ k * (1 + d : ℝ) ^ a * Real.log (2 * n / δ) / (β * ε) ^ 2) :=
  @LindbladStructLearn.Mach.B.cost18
end LindbladStructLearn.Mach.B
