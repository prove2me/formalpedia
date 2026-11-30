-- Prove2me | solution 1 for CaiZhuInfo.Matrix.projected_prediction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:23.888125+00:00
-- url     : https://prove2.me/submissions/b2b4a490-8dbb-4388-9a56-a97c2b62e6ff

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Theorems.hex_79.hex_47.Thm_CaiZhuInfo_Matrix_any_decoder_prediction
import Theorems.hex_f7.hex_55.Thm_CaiZhuInfo_Matrix_exact_prediction

open MeasureTheory
open scoped Classical ENNReal
open CaiZhuInfo.Matrix

namespace CZ_MAT

theorem mass_nonneg {A : Type} (p : PMF A) (a : A) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem mass_sum {A : Type} [Fintype A] (p : PMF A) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

theorem mass_map {A B : Type} [Fintype A] (p : PMF A) (f : A → B) (b : B) :
    mass (p.map f) b = ∑ a, if f a = b then mass p a else 0 := by
  unfold mass
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · simp [h]
  · have h' : ¬ b = f a := fun e => h e.symm
    simp [h, h']

theorem mean_map {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (f : A → B) (g : B → ℝ) :
    mean (p.map f) g = mean p (fun a => g (f a)) := by
  unfold mean
  simp_rw [mass_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

theorem mass_map_equiv {A B : Type} [Fintype A] (p : PMF A) (e : A ≃ B) (b : B) :
    mass (p.map e) b = mass p (e.symm b) := by
  rw [mass_map]
  have : ∀ a, (e a = b ↔ a = e.symm b) := fun a => by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp_rw [this]
  simp

theorem uniformDivergence_map_equiv {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (e : A ≃ B) :
    uniformDivergence (p.map e) = uniformDivergence p := by
  unfold uniformDivergence finiteEntropy FuchsVdGraaf.entropy
  rw [Fintype.card_congr e]
  congr 2
  simp_rw [mass_map_equiv]
  exact e.symm.sum_comp (fun a => mass p a * Real.logb 2 (mass p a))

/-- vectorization of a `d × m` matrix -/
def vecE (F : Type) (d m : ℕ) : Mat F d m ≃ Vec F (d * m) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv A := by funext i j; simp
  right_inv v := by funext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)

theorem vecE_apply {F : Type} {d m : ℕ} (A : Mat F d m) (i : Fin d) (j : Fin m) :
    vecE F d m A (finProdFinEquiv (i, j)) = A i j := by
  show A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = A i j
  rw [Equiv.symm_apply_apply]

theorem inner_vecE {F : Type} [Field F] {d m : ℕ} (A B : Mat F d m) :
    innerProduct (vecE F d m A) (vecE F d m B) = CaiZhuInfo.Matrix.frobenius A B := by
  unfold innerProduct CaiZhuInfo.Matrix.frobenius
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [vecE_apply]

theorem card_gt_one (F : Type) [Field F] [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

theorem errz_le {A B V : Type} [Fintype A] [Fintype B] {F : Type} [Fintype F]
    (p : PMF A) (q : PMF B) (T : A → B → F) (ψ : B → V) (S : A → V → F)
    (hT : ∀ X Y, T X Y = S X (ψ Y)) (w : B → F) (z : V → F)
    (hz : ∀ v a, (∑ X, mass p X * (if S X v = a then 1 else 0)) ≤
      ∑ X, mass p X * (if S X v = z v then 1 else 0)) :
    mean p (fun X => mean q (fun Y => if z (ψ Y) = T X Y then 0 else 1)) ≤
      mean p (fun X => mean q (fun Y => if w Y = T X Y then 0 else 1)) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun X Y => mass p X * (mass q Y * _))]
  refine Finset.sum_le_sum fun Y _ => ?_
  have key : ∀ a : F, ∑ X, mass p X * (mass q Y * (if a = T X Y then 0 else 1)) =
      mass q Y * (1 - ∑ X, mass p X * (if S X (ψ Y) = a then 1 else 0)) := by
    intro a
    calc ∑ X, mass p X * (mass q Y * (if a = T X Y then 0 else 1))
        = ∑ X, (mass q Y * mass p X - mass q Y * (mass p X * (if S X (ψ Y) = a then 1 else 0))) := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [hT]
          by_cases h : a = S X (ψ Y)
          · simp [h]
          · have h' : ¬ S X (ψ Y) = a := fun e => h e.symm
            simp [h, h']; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass_sum]; ring
  rw [key, key]
  exact mul_le_mul_of_nonneg_left (by linarith [hz (ψ Y) (w Y)]) (mass_nonneg q Y)

end CZ_MAT

open CZ_MAT in
theorem solution {F : Type} [Field F] [Fintype F]
    (d t s m : ℕ) (hd : 0 < d) (hm : 0 < m) (L : Mat F d t) (R : Mat F d s)
    (p : PMF (Mat F t m)) (q : PMF (Mat F s m)) (w : Mat F s m → F) :
    let η : ℝ := mean p (fun X => mean q (fun Y =>
      if w Y = frobenius (L * X) (R * Y) then 0 else 1))
    ((d : ℝ) * m * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * η) - c₀ ≤
      uniformDivergence (projectedLaw L p) + uniformDivergence (projectedLaw R q)) ∧
    (η = 0 → (d : ℝ) * m * logTwo (Fintype.card F) ≤
      uniformDivergence (projectedLaw L p) + uniformDivergence (projectedLaw R q)) := by
  intro η
  set e := vecE F d m
  set P : PMF (Vec F (d * m)) := (projectedLaw L p).map e
  set Q : PMF (Vec F (d * m)) := (projectedLaw R q).map e
  have hP : uniformDivergence P = uniformDivergence (projectedLaw L p) :=
    uniformDivergence_map_equiv _ e
  have hQ : uniformDivergence Q = uniformDivergence (projectedLaw R q) :=
    uniformDivergence_map_equiv _ e
  -- optimal decoder
  have hex : ∀ v : Vec F (d * m), ∃ a : F, ∀ b : F,
      (∑ X, mass p X * (if innerProduct (e (L * X)) v = b then 1 else 0)) ≤
      ∑ X, mass p X * (if innerProduct (e (L * X)) v = a then 1 else 0) := by
    intro v
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
      (fun b => ∑ X, mass p X * (if innerProduct (e (L * X)) v = b then 1 else 0))
      Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose z hz using hex
  have herr_eq : predictionError P Q innerProduct z =
      mean p (fun X => mean q (fun Y => if z (e (R * Y)) = CaiZhuInfo.Matrix.frobenius (L * X) (R * Y) then 0 else 1)) := by
    unfold predictionError
    simp only [P, Q, projectedLaw, PMF.map_comp]
    rw [mean_map]
    congr 1; funext X
    rw [mean_map]
    congr 1; funext Y
    simp only [Function.comp_apply, e, inner_vecE]
  have herr_le : predictionError P Q innerProduct z ≤ η := by
    rw [herr_eq]
    exact errz_le p q (fun X Y => CaiZhuInfo.Matrix.frobenius (L * X) (R * Y)) (fun Y => e (R * Y))
      (fun X v => innerProduct (e (L * X)) v) (fun X Y => (inner_vecE _ _).symm) w z
      (fun v a => hz v a)
  have herr_nn : 0 ≤ predictionError P Q innerProduct z := by
    unfold predictionError mean
    refine Finset.sum_nonneg fun X _ => mul_nonneg (mass_nonneg _ _) ?_
    refine Finset.sum_nonneg fun Y _ => mul_nonneg (mass_nonneg _ _) ?_
    dsimp only
    split_ifs <;> norm_num
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have hc : 0 ≤ (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) := by
    have := card_gt_one F
    exact div_nonneg (by linarith) (by linarith)
  have hlog : 0 ≤ logTwo (Fintype.card F : ℝ) :=
    Real.logb_nonneg (by norm_num) (card_gt_one F).le
  have hcast : ((d * m : ℕ) : ℝ) = (d : ℝ) * m := by push_cast; ring
  constructor
  · have h := any_decoder_prediction (d * m) hdm P Q z
    rw [hcast, hP, hQ] at h
    have : (d : ℝ) * m * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * η) ≤
        (d : ℝ) * m * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * predictionError P Q innerProduct z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  · intro h0
    have hz0 : predictionError P Q innerProduct z = 0 := le_antisymm (h0 ▸ herr_le) herr_nn
    have h := exact_prediction (d * m) hdm P Q z hz0
    rw [hcast, hP, hQ] at h
    exact h
