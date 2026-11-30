-- Prove2me | solution 1 for LindbladStructLearn.Urs.Ef_Wt_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:49.60338+00:00
-- url     : https://prove2.me/submissions/e8286710-294e-4d67-bc0f-b25092cbf5d5

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail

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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma paulisOn_eq_piFinset {n : ℕ} (S : Finset (Fin n)) :
    paulisOn S = Fintype.piFinset (fun i => if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) := by
  ext R
  rw [paulisOn, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, support, Finset.subset_iff, Finset.mem_filter]
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false, Finset.mem_singleton]
      by_contra hR
      exact hi (h hR)
  · intro h i hi
    by_contra hiS
    have := h i
    simp [hiS] at this
    exact hi this
end LindbladStructLearn.FourierAux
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma card_paulisOn (S : Finset (Fin n)) : (paulisOn S).card = 4 ^ S.card := by
  rw [paulisOn_eq_piFinset, Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) : Finset (Fin 4)).card =
      if i ∈ S then 4 else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma mem_paulisOn_iff (S : Finset (Fin n)) (R : Pauli n) : R ∈ paulisOn S ↔ support R ⊆ S := by
  rw [paulisOn, Finset.mem_filter]; simp
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma norm_pauliAvg_le (S : Finset (Fin n)) (f : Pauli n → ℂ) (B : ℝ) (hf : ∀ R, support R ⊆ S → ‖f R‖ ≤ B) :
    ‖pauliAvg S f‖ ≤ B := by
  unfold pauliAvg
  have hc : ((paulisOn S).card : ℝ) = 4 ^ S.card := by rw [card_paulisOn]; push_cast; rfl
  rw [norm_div, norm_pow]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4, div_le_iff₀ (by positivity)]
  calc ‖∑ R ∈ paulisOn S, f R‖ ≤ ∑ R ∈ paulisOn S, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun R hR => hf R ((mem_paulisOn_iff S R).1 hR))
    _ = B * 4 ^ S.card := by rw [Finset.sum_const, nsmul_eq_mul, hc, mul_comm]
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
lemma sum_piFinset_succ {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (Y : Finset ι) (m : ℕ)
    (g : (Fin (m + 1) → ι) → M) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Y), g w =
      ∑ i ∈ Y, ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g (Fin.cons i w) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun w => (w 0, Fin.tail w)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa using hp.1
    · simpa using hp.2 l
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨hw 0, fun l => hw l.succ⟩
  · intro p _; simp
  · intro w _; simp
  · intro p _; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma pow_sum_words {ι R : Type*} [DecidableEq ι] [Ring R] (Y : Finset ι) (a : ι → R) (m : ℕ) :
    (∑ i ∈ Y, a i) ^ m =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), (List.ofFn fun l => a (w l)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, sum_piFinset_succ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma prod_ofFn_smul {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (c : Fin m → ℂ) (M : Fin m → R) :
    (List.ofFn fun l => c l • M l).prod = (∏ l, c l) • (List.ofFn M).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      smul_mul_smul_comm, mul_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma sum_sup_sign {ι : Type*} [DecidableEq ι] (X : Finset ι) :
    ∀ R ⊆ X, ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) =
      if R = X then 1 else 0 := by
  induction X using Finset.induction_on with
  | empty =>
    intro R hR
    rw [Finset.subset_empty] at hR; subst hR; simp
  | insert a X ha ih =>
    intro R hR
    rw [Finset.sum_powerset_insert ha]
    have hsd1 : ∀ Y ⊆ X, insert a X \ Y = insert a (X \ Y) := by
      intro Y hY; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha (hY h)⟩
        · exact ⟨Or.inr h1, h2⟩
    have hsd2 : ∀ Y ⊆ X, insert a X \ insert a Y = X \ Y := by
      intro Y hY; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · subst h; exact ha h1
        · exact h2 h
    by_cases haR : a ∈ R
    ·
      have h1 : ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (insert a X \ Y).card else 0) = 0 := by
        refine Finset.sum_eq_zero fun Y hY => ?_
        rw [if_neg]; intro h; exact ha (Finset.mem_powerset.1 hY (h haR))
      have hR' : R.erase a ⊆ X := by
        intro x hx
        obtain ⟨hxa, hxR⟩ := Finset.mem_erase.1 hx
        rcases Finset.mem_insert.1 (hR hxR) with h | h
        · exact absurd h hxa
        · exact h
      have h2 : ∑ Y ∈ X.powerset, (if R ⊆ insert a Y then (-1 : ℤ) ^ (insert a X \ insert a Y).card else 0)
          = ∑ Y ∈ X.powerset, (if R.erase a ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hsd2 Y (Finset.mem_powerset.1 hY)]
        congr 1
        exact propext ⟨fun h x hx => by
          obtain ⟨hxa, hxR⟩ := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 (h hxR) with h' | h'
          · exact absurd h' hxa
          · exact h', fun h x hx => by
          by_cases hxa : x = a
          · subst hxa; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.2 ⟨hxa, hx⟩))⟩
      rw [h1, h2, ih _ hR', zero_add]
      congr 1
      exact propext ⟨fun h => by rw [← h, Finset.insert_erase haR], fun h => by
        rw [h, Finset.erase_insert ha]⟩
    · have hRX : R ⊆ X := by
        intro x hx
        rcases Finset.mem_insert.1 (hR hx) with h | h
        · subst h; exact absurd hx haR
        · exact h
      have h1 : ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (insert a X \ Y).card else 0) =
          - ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hsd1 Y (Finset.mem_powerset.1 hY),
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_sdiff.1 h).1)]
        split_ifs <;> ring
      have h2 : ∑ Y ∈ X.powerset, (if R ⊆ insert a Y then (-1 : ℤ) ^ (insert a X \ insert a Y).card else 0)
          = ∑ Y ∈ X.powerset, (if R ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [hsd2 Y (Finset.mem_powerset.1 hY)]
        congr 1
        exact propext ⟨fun h x hx => by
          rcases Finset.mem_insert.1 (h hx) with h' | h'
          · subst h'; exact absurd hx haR
          · exact h', fun h => h.trans (Finset.subset_insert _ _)⟩
      rw [h1, h2, neg_add_cancel, if_neg]
      intro h; exact haR (h ▸ Finset.mem_insert_self a X)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma words_incl_excl {ι M : Type*} [DecidableEq ι] [AddCommGroup M] (X : Finset ι) (m : ℕ)
    (g : (Fin m → ι) → M) :
    ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g w =
      ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => X)).filter (fun w => Finset.univ.image w = X), g w := by
  have e : ∀ Y ∈ X.powerset, ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g w =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => X), if Finset.univ.image w ⊆ Y then g w else 0 := by
    intro Y hY
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.image_subset_iff, Finset.mem_univ,
      true_implies]
    exact ⟨fun h => ⟨fun l => Finset.mem_powerset.1 hY (h l), h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl fun Y hY => by rw [e Y hY]]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hsub : Finset.univ.image w ⊆ X := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hx
    exact Fintype.mem_piFinset.1 hw l
  have := sum_sup_sign X _ hsub
  calc ∑ Y ∈ X.powerset, (-1 : ℤ) ^ (X \ Y).card • (if Finset.univ.image w ⊆ Y then g w else 0)
      = (∑ Y ∈ X.powerset, (if Finset.univ.image w ⊆ Y then (-1 : ℤ) ^ (X \ Y).card else 0)) • g w := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun Y _ => ?_
        split_ifs <;> simp
    _ = if Finset.univ.image w = X then g w else 0 := by
        rw [this]; split_ifs <;> simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma sign_smul_eq (k : ℕ) (x : ℂ) : (-1 : ℤ) ^ k • x = (-1 : ℂ) ^ k * x := by
  rw [zsmul_eq_mul]; push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma sign_smul_eq_real (k : ℕ) (x : ℝ) : (-1 : ℤ) ^ k • x = (-1 : ℝ) ^ k * x := by
  rw [zsmul_eq_mul]; push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
lemma alt_exp_sum (C : Finset ι) (r : ι → ℝ) :
    ∑ Y ∈ C.powerset, (-1 : ℝ) ^ (C \ Y).card * Real.exp (∑ i ∈ Y, r i) =
      ∏ i ∈ C, (Real.exp (r i) - 1) := by
  have := Finset.prod_add (fun i => Real.exp (r i)) (fun _ => (-1 : ℝ)) C
  simp only [Finset.prod_const] at this
  rw [show (∏ i ∈ C, (Real.exp (r i) - 1)) = ∏ i ∈ C, (Real.exp (r i) + -1) by simp [sub_eq_add_neg],
    this]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Real.exp_sum, mul_comm]
end LindbladStructLearn.Gibbs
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
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma onePauli_row (p : Fin 4) (x : Bool) : ∑ y, ‖onePauli p x y‖ = 1 := by
  fin_cases p <;> cases x <;> simp [onePauli, Fintype.sum_bool]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma onePauli_col (p : Fin 4) (y : Bool) : ∑ x, ‖onePauli p x y‖ = 1 := by
  fin_cases p <;> cases y <;> simp [onePauli, Fintype.sum_bool]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma pauli_row (P : Pauli n) (x : Qubits n) : ∑ y, ‖pauliMatrix P x y‖ = 1 := by
  simp only [pauliMatrix, norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖onePauli (P i) (x i) b‖)]
  simp only [onePauli_row, Finset.prod_const_one]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma pauli_col (P : Pauli n) (y : Qubits n) : ∑ x, ‖pauliMatrix P x y‖ = 1 := by
  simp only [pauliMatrix, norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖onePauli (P i) b (y i)‖)]
  simp only [onePauli_col, Finset.prod_const_one]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_pauli (P : Pauli n) : RowB (pauliMatrix P) := fun x => (pauli_row P x).le
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma colB_pauli (P : Pauli n) : ColB (pauliMatrix P) := fun y => (pauli_col P y).le
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_one {I : Type*} [Fintype I] [DecidableEq I] : RowB (1 : Matrix I I ℂ) := by
  intro i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Matrix.one_apply, Ne.symm h]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma colB_one {I : Type*} [Fintype I] [DecidableEq I] : ColB (1 : Matrix I I ℂ) := by
  intro j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Matrix.one_apply, h]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_mul {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : RowB A) (hB : RowB B) :
    RowB (A * B) := by
  intro i
  calc ∑ j, ‖(A * B) i j‖ ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (by simp [norm_mul])
    _ = ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ k, ‖A i k‖ * 1 := by
        gcongr with k; exact hB k
    _ ≤ 1 := by simpa using hA i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma colB_mul {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : ColB A) (hB : ColB B) :
    ColB (A * B) := by
  intro j
  calc ∑ i, ‖(A * B) i j‖ ≤ ∑ i, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (by simp [norm_mul])
    _ = ∑ k, (∑ i, ‖A i k‖) * ‖B k j‖ := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ ∑ k, 1 * ‖B k j‖ := by
        gcongr with k; exact hA k
    _ ≤ 1 := by simpa using hB j
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_conjTranspose {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : ColB A) : RowB Aᴴ := by
  intro i; simpa [Matrix.conjTranspose_apply] using hA i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma entry_le_of_rowB {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : RowB A) (i j : I) :
    ‖A i j‖ ≤ 1 :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (hA i)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma linfty_le {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (⟨c, hc⟩ : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    have h' : ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ ((⟨c, hc⟩ : NNReal) : ℝ) := by
      simpa [NNReal.coe_sum] using h i
    exact NNReal.coe_le_coe.1 h'
  exact_mod_cast (NNReal.coe_le_coe.2 this)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma row_le_linfty {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (i : I) : ∑ j, ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  have h2 := NNReal.coe_le_coe.2 this
  push_cast at h2
  exact h2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_one_super_le : ‖(1 : Super (Qubits n) (Qubits n))‖ ≤ 1 :=
  linfty_le _ 1 zero_le_one fun i => rowB_one i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_leftRight_le {a b : Op (Qubits n)} (ha : RowB a) (hb : ColB b) : ‖leftRight a b‖ ≤ 1 := by
  refine linfty_le _ 1 zero_le_one fun ij => ?_
  rw [Fintype.sum_prod_type]
  simp only [leftRight, norm_mul]
  calc ∑ r, ∑ s, ‖a ij.1 r‖ * ‖b s ij.2‖ = (∑ r, ‖a ij.1 r‖) * ∑ s, ‖b s ij.2‖ := by
        rw [Finset.sum_mul_sum]
    _ ≤ 1 := mul_le_one₀ (ha _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hb _)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_Lt_le (P : Pauli n × Pauli n) : ‖Lt P‖ ≤ 2 := by
  have h21r : RowB (pauliMatrix P.2 * pauliMatrix P.1) := rowB_mul (rowB_pauli _) (rowB_pauli _)
  have h21c : ColB (pauliMatrix P.2 * pauliMatrix P.1) := colB_mul (colB_pauli _) (colB_pauli _)
  unfold Lt
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have e1 := norm_leftRight_le (rowB_pauli P.1) (colB_pauli P.2)
  have e2 := norm_leftRight_le h21r (colB_one (I := Qubits n))
  have e3 := norm_leftRight_le (rowB_one (I := Qubits n)) h21c
  have e4 := norm_add_le (leftRight (pauliMatrix P.2 * pauliMatrix P.1) 1)
    (leftRight 1 (pauliMatrix P.2 * pauliMatrix P.1))
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_ntr_mul_le (Y X : Op (Qubits n)) (hY : RowB Y) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ i j, ‖X i j‖ ≤ B) : ‖ntr (Y * X)‖ ≤ B := by
  unfold ntr
  rw [norm_div, Matrix.trace]
  have hcard : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Qubits]
  have hc : ‖(2 : ℂ) ^ n‖ = (Fintype.card (Qubits n) : ℝ) := by
    rw [hcard, norm_pow]; norm_num
  rw [hc, div_le_iff₀ (by rw [hcard]; positivity)]
  calc ‖∑ i, (Y * X).diag i‖ ≤ ∑ i, ∑ j, ‖Y i j‖ * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hX j i) (norm_nonneg _)
    _ = ∑ i, (∑ j, ‖Y i j‖) * B := by simp [Finset.sum_mul]
    _ ≤ ∑ _i : Qubits n, 1 * B := by gcongr with i; exact hY i
    _ = B * (Fintype.card (Qubits n) : ℝ) := by simp [mul_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma applySuper_entry_le (M : Super (Qubits n) (Qubits n)) (R : Pauli n) (i j : Qubits n) :
    ‖applySuper M (pauliMatrix R) i j‖ ≤ ‖M‖ := by
  refine le_trans ?_ (row_le_linfty M (i, j))
  rw [Fintype.sum_prod_type]
  unfold applySuper
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (entry_le_of_rowB (rowB_pauli R) r s)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_pauliAvg_le (S : Finset (Fin n)) (f : Pauli n → ℂ) (B : ℝ)
    (h : ∀ R, ‖f R‖ ≤ B) : ‖pauliAvg S f‖ ≤ B := by
  unfold pauliAvg
  rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by positivity)]
  calc ‖∑ R ∈ paulisOn S, f R‖ ≤ ∑ R ∈ paulisOn S, B := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun R _ => h R)
    _ = B * 4 ^ S.card := by rw [Finset.sum_const, card_paulisOn, nsmul_eq_mul]; push_cast; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_locFourier_le (M : Super (Qubits n) (Qubits n)) (Q : Pauli n × Pauli n) :
    ‖locFourier M Q‖ ≤ ‖M‖ := by
  unfold locFourier
  refine norm_pauliAvg_le _ _ _ fun R => ?_
  refine norm_ntr_mul_le _ _ ?_ _ (norm_nonneg _) (fun i j => applySuper_entry_le M R i j)
  unfold chi
  exact rowB_conjTranspose (colB_mul (colB_mul (colB_pauli _) (colB_pauli _)) (colB_pauli _))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma LfL_apply (Q : Pauli n × Pauli n) (M : Super (Qubits n) (Qubits n)) :
    LfL Q M = locFourier M Q := rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma norm_word_le : ∀ {m : ℕ} (f : Fin m → Pauli n × Pauli n),
    ‖(List.ofFn fun l => Lt (f l)).prod‖ ≤ 2 ^ m
  | 0, _ => by simpa using (norm_one_super_le (n := n))
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (norm_Lt_le _) (norm_word_le fun l => f l.succ) (norm_nonneg _) (by norm_num)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Lsum_smul (t : ℝ) (y : ι → ℂ) (Y : Finset ι) :
    (t : ℂ) • Lsum T y Y = ∑ b ∈ Y, ((t : ℂ) * y b) • Lt (T b) := by
  unfold Lsum; rw [Finset.smul_sum]; simp_rw [smul_smul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma locFourier_pow (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (m : ℕ) :
    locFourier (((t : ℂ) • Lsum T y Y) ^ m) Q =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wE T t y Q w := by
  rw [Lsum_smul, pow_sum_words, ← LfL_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prod_ofFn_smul (fun l => (t : ℂ) * y (w l)) (fun l => Lt (T (w l))), map_smul, LfL_apply]
  rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma norm_wE_le (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (Q : Pauli n × Pauli n) {m : ℕ} (w : Fin m → ι) :
    ‖wE T t y Q w‖ ≤ ∏ l, (2 * t * ‖y (w l)‖) := by
  unfold wE
  rw [norm_mul, norm_prod]
  have h1 := (norm_locFourier_le ((List.ofFn fun l => Lt (T (w l))).prod) Q).trans
    (norm_word_le fun l => T (w l))
  have e : ∏ l, (2 * t * ‖y (w l)‖) = (∏ l, ‖(t : ℂ) * y (w l)‖) * 2 ^ m := by
    rw [mul_comm, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_hasSum (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) :
    HasSum (fun m : ℕ => ((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wE T t y Q w) (Ef T t y Y Q) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • Lsum T y Y)
  have h2 := h1.mapL (LinearMap.toContinuousLinearMap (LfL Q))
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul, LfL_apply, smul_eq_mul,
    locFourier_pow] at h2
  exact h2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Ef_Wt_bound (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι) :
    ‖Wt (fun Y => Ef T t y Y Q) C‖ ≤ ∏ b ∈ C, (Real.exp (2 * t * ‖y b‖) - 1) := by
  set r : ι → ℝ := fun b => 2 * t * ‖y b‖ with hr
  have hs := fun Y => Ef_hasSum T t y Y Q
  have hW : HasSum (fun m : ℕ => ∑ Y ∈ C.powerset, (-1 : ℂ) ^ (C \ Y).card * (((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wE T t y Q w)) (Wt (fun Y => Ef T t y Y Q) C) := by
    unfold Wt
    exact hasSum_sum fun Y _ => (hs Y).mul_left _
  have hterm : ∀ m : ℕ, ∑ Y ∈ C.powerset, (-1 : ℂ) ^ (C \ Y).card * (((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wE T t y Q w) =
      ((m.factorial : ℂ))⁻¹ * ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => C)).filter
        (fun w => Finset.univ.image w = C), wE T t y Q w := by
    intro m
    rw [← words_incl_excl C m (fun w => wE T t y Q w), Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [sign_smul_eq]; ring
  have hrs : ∀ Y : Finset ι, HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m)
      (Real.exp (∑ i ∈ Y, r i)) := by
    intro Y
    have := NormedSpace.expSeries_div_hasSum_exp (∑ i ∈ Y, r i)
    rw [← Real.exp_eq_exp_ℝ] at this
    have e : (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m) =
        fun m : ℕ => (∑ i ∈ Y, r i) ^ m / (m.factorial : ℝ) := by
      funext m; rw [div_eq_inv_mul]
    rw [e]; exact this
  have hB : HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => C)).filter
        (fun w => Finset.univ.image w = C), ∏ l, r (w l)) (∏ i ∈ C, (Real.exp (r i) - 1)) := by
    rw [← alt_exp_sum]
    have h := hasSum_sum (fun Y (_ : Y ∈ C.powerset) => (hrs Y).mul_left ((-1 : ℝ) ^ (C \ Y).card))
    have e : (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * ∑ w ∈ (Fintype.piFinset (fun _ : Fin m => C)).filter
        (fun w => Finset.univ.image w = C), ∏ l, r (w l)) = fun m : ℕ => ∑ Y ∈ C.powerset,
          (-1 : ℝ) ^ (C \ Y).card * (((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m) := by
      funext m
      rw [← words_incl_excl C m (fun w => ∏ l, r (w l)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [sign_smul_eq_real, Finset.sum_pow']
      ring
    rw [e]; exact h
  refine hW.norm_le_of_bounded hB fun m => ?_
  rw [hterm, norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  exact norm_wE_le T t ht y Q w
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι),
    ‖Wt (fun Y => Ef T t y Y Q) C‖ ≤ ∏ b ∈ C, (Real.exp (2 * t * ‖y b‖) - 1) :=
  @LindbladStructLearn.Urs.Ef_Wt_bound
end LindbladStructLearn.Urs
