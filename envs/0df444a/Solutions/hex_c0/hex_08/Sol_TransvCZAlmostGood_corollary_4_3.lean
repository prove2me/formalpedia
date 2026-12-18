-- Prove2me | solution 1 for TransvCZAlmostGood.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:41:27.568474+00:00
-- url     : https://prove2.me/submissions/98f27256-cd41-46c6-8621-209df74c9cd5

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid
import Theorems.hex_e5.hex_13.Thm_RandProdExp_TwoSided_lemma_4_5

open Classical

namespace W3A17C

open Finset RandProdExp.TwoSided TransvCZAlmostGood

variable {F : Type} [Field F]

/-- evaluations of a polynomial of degree `< m` form a Reed–Solomon codeword. -/
lemma rs_eval_mem {n m : ℕ} (x : Fin n → F) (P : Polynomial F) (hP : P.natDegree < m) :
    (fun a => P.eval (x a)) ∈ rsCode x m := by
  have h : (fun a => P.eval (x a)) = ∑ j : Fin m, P.coeff j • (fun a => x a ^ (j : ℕ)) := by
    funext a
    rw [Polynomial.eval_eq_sum_range' hP, Finset.sum_apply, Finset.sum_range (fun j =>
      P.coeff j * x a ^ j)]
    simp
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma prod_update_eq {t n : ℕ} (y : Fin t → Fin n) (i : Fin t) (s : Fin n)
    (f : Fin t → Fin n → F) (e : Fin t → ℕ) :
    ∏ j, f j (Function.update y i s j) ^ e j =
      f i s ^ e i * ∏ j ∈ univ.erase i, f j (y j) ^ e j := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- tensor evaluations are tensor codewords. -/
lemma tensorEval_mem {t n m : ℕ} (x : Fin t → Fin n → F) (c : (Fin t → Fin m) → F) :
    (fun a => tensorEval x c a) ∈ tensorCode (fun j => rsCode (x j) m) := by
  unfold tensorCode
  rw [Submodule.mem_iInf]
  intro i y
  have h : restrictLine (fun a => tensorEval x c a) i y =
      ∑ e : Fin t → Fin m, (c e * ∏ j ∈ univ.erase i, x j (y j) ^ (e j : ℕ)) •
        (fun s => x i s ^ (e i : ℕ)) := by
    funext s
    simp only [restrictLine, tensorEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [prod_update_eq y i s x (fun j => (e j : ℕ))]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun e _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, rfl⟩)

/-- Lagrange interpolation identity on a finite index set. -/
lemma lagrange_sum {n : ℕ} (v : Fin n → F) (hv : Function.Injective v) (I : Finset (Fin n))
    (g : Fin n → F) (a' : Fin n) (ha' : a' ∈ I) :
    ∑ a ∈ I, (Lagrange.basis I v a).eval (v a') * g a = g a' := by
  rw [Finset.sum_eq_single a']
  · rw [Lagrange.eval_basis_self (hv.injOn) ha', one_mul]
  · intro a _ ha
    rw [Lagrange.eval_basis_of_ne ha ha', zero_mul]
  · intro h; exact absurd ha' h

lemma natDegree_basis_lt {n m : ℕ} (v : Fin n → F) (hv : Function.Injective v)
    (I : Finset (Fin n)) (hI : I.card ≤ m) (a : Fin n) (ha : a ∈ I) :
    (Lagrange.basis I v a).natDegree < m := by
  rw [Lagrange.natDegree_basis hv.injOn ha]
  have : 0 < I.card := Finset.card_pos.2 ⟨a, ha⟩
  omega


section Ext2

variable {n m : ℕ} (x : Fin 2 → Fin n → F)

/-- full-row and full-column indices. -/
noncomputable def rowIdx (M : Set (Fin 2 → Fin n)) : Finset (Fin n) :=
  univ.filter (fun a => ∀ z : Fin 2 → Fin n, z 0 = a → z ∈ M)

noncomputable def colIdx (M : Set (Fin 2 → Fin n)) : Finset (Fin n) :=
  univ.filter (fun b => ∀ z : Fin 2 → Fin n, z 1 = b → z ∈ M)

/-- the interpolation (4.30) of the data on the full lines. -/
noncomputable def lineInterp (M : Set (Fin 2 → Fin n)) (f : (Fin 2 → Fin n) → F)
    (y : Fin 2 → Fin n) : F :=
  (∑ a ∈ rowIdx M, (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
      f (Function.update y 0 a)) +
    (∑ b ∈ colIdx M, (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
      f (Function.update y 1 b)) -
    ∑ a ∈ rowIdx M, ∑ b ∈ colIdx M, (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
      (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
        f (Function.update (Function.update y 0 a) 1 b)

lemma upd_comm01 (y : Fin 2 → Fin n) (a b : Fin n) :
    Function.update (Function.update y 0 a) 1 b = Function.update (Function.update y 1 b) 0 a :=
  Function.update_comm (by decide) _ _ _

lemma lineInterp_row (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 2 → Fin n))
    (f : (Fin 2 → Fin n) → F) (y : Fin 2 → Fin n) (hy : y 0 ∈ rowIdx M) :
    lineInterp x M f y = f y := by
  unfold lineInterp
  have h1 := lagrange_sum (x 0) (hx 0) (rowIdx M) (fun a => f (Function.update y 0 a)) (y 0) hy
  simp only [Function.update_eq_self] at h1
  rw [h1]
  have h2 : ∑ a ∈ rowIdx M, ∑ b ∈ colIdx M, (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
      (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
        f (Function.update (Function.update y 0 a) 1 b) =
      ∑ b ∈ colIdx M, (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
        f (Function.update y 1 b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 := lagrange_sum (x 0) (hx 0) (rowIdx M)
      (fun a => (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
        f (Function.update (Function.update y 0 a) 1 b)) (y 0) hy
    simp only [Function.update_eq_self] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h2]; ring

lemma lineInterp_col (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 2 → Fin n))
    (f : (Fin 2 → Fin n) → F) (y : Fin 2 → Fin n) (hy : y 1 ∈ colIdx M) :
    lineInterp x M f y = f y := by
  unfold lineInterp
  have h1 := lagrange_sum (x 1) (hx 1) (colIdx M) (fun b => f (Function.update y 1 b)) (y 1) hy
  simp only [Function.update_eq_self] at h1
  rw [h1]
  have h2 : ∑ a ∈ rowIdx M, ∑ b ∈ colIdx M, (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
      (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
        f (Function.update (Function.update y 0 a) 1 b) =
      ∑ a ∈ rowIdx M, (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
        f (Function.update y 0 a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 := lagrange_sum (x 1) (hx 1) (colIdx M)
      (fun b => (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
        f (Function.update (Function.update y 0 a) 1 b)) (y 1) hy
    have e : Function.update (Function.update y 0 a) 1 (y 1) = Function.update y 0 a := by
      funext k; fin_cases k <;> simp
    simp only [e] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h2]; ring


lemma lineInterp_mem (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 2 → Fin n))
    (f : (Fin 2 → Fin n) → F) (hf : f ∈ localWords M (fun j => rsCode (x j) m))
    (hI1 : (rowIdx M).card ≤ m) (hI2 : (colIdx M).card ≤ m) :
    lineInterp x M f ∈ tensorCode (fun j => rsCode (x j) m) := by
  unfold tensorCode
  rw [Submodule.mem_iInf]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  intro i
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · intro y
    have h : restrictLine (lineInterp x M f) 0 y =
        (∑ a ∈ rowIdx M, f (Function.update y 0 a) •
          (fun s => (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 s))) +
        (∑ b ∈ colIdx M, (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) •
          restrictLine f 0 (Function.update y 1 b)) -
        ∑ a ∈ rowIdx M, ∑ b ∈ colIdx M, ((Lagrange.basis (colIdx M) (x 1) b).eval (x 1 (y 1)) *
          f (Function.update (Function.update y 0 a) 1 b)) •
          (fun s => (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 s)) := by
      funext s
      simp only [restrictLine, lineInterp, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Function.update_self, Function.update_of_ne h10,
        Function.update_idem]
      simp only [upd_comm01 y s]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [h]
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
        (rs_eval_mem (x 0) _ (natDegree_basis_lt (x 0) (hx 0) _ hI1 a ha))
    · refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
      apply hf.2 0 (Function.update y 1 b)
      intro w hw
      have hb' := (Finset.mem_filter.1 hb).2
      apply hb' w
      have := hw 1 h10
      rw [this]; simp
    · exact Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _
          (rs_eval_mem (x 0) _ (natDegree_basis_lt (x 0) (hx 0) _ hI1 a ha))
  · intro y
    have h : restrictLine (lineInterp x M f) 1 y =
        (∑ a ∈ rowIdx M, (Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) •
          restrictLine f 1 (Function.update y 0 a)) +
        (∑ b ∈ colIdx M, f (Function.update y 1 b) •
          (fun s => (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 s))) -
        ∑ a ∈ rowIdx M, ∑ b ∈ colIdx M, ((Lagrange.basis (rowIdx M) (x 0) a).eval (x 0 (y 0)) *
          f (Function.update (Function.update y 0 a) 1 b)) •
          (fun s => (Lagrange.basis (colIdx M) (x 1) b).eval (x 1 s)) := by
      funext s
      simp only [restrictLine, lineInterp, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Function.update_self, Function.update_of_ne h01,
        Function.update_idem]
      have e : ∀ a : Fin n, Function.update (Function.update y 1 s) 0 a =
          Function.update (Function.update y 0 a) 1 s := fun a => (upd_comm01 y a s).symm
      simp only [e, Function.update_idem]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [h]
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
      apply hf.2 1 (Function.update y 0 a)
      intro w hw
      have ha' := (Finset.mem_filter.1 ha).2
      apply ha' w
      have := hw 0 h01
      rw [this]; simp
    · exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _
        (rs_eval_mem (x 1) _ (natDegree_basis_lt (x 1) (hx 1) _ hI2 b hb))
    · exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b hb =>
        Submodule.smul_mem _ _
          (rs_eval_mem (x 1) _ (natDegree_basis_lt (x 1) (hx 1) _ hI2 b hb))


lemma axisLine_congr' {t : ℕ} (j : Fin t) {y z : Fin t → Fin n} (h : ∀ i, i ≠ j → y i = z i) :
    axisLine j y = axisLine j z := by
  ext w
  simp only [axisLine, Set.mem_setOf_eq]
  constructor
  · intro hw i hi; rw [hw i hi, h i hi]
  · intro hw i hi; rw [hw i hi, h i hi]

lemma mem_axisLine0 {y w : Fin 2 → Fin n} : w ∈ axisLine 0 y ↔ w 1 = y 1 := by
  simp only [axisLine, Set.mem_setOf_eq]
  constructor
  · intro h; exact h 1 (by decide)
  · intro h i hi
    have : i = 1 := by fin_cases i <;> simp_all
    subst this; exact h

lemma mem_axisLine1 {y w : Fin 2 → Fin n} : w ∈ axisLine 1 y ↔ w 0 = y 0 := by
  simp only [axisLine, Set.mem_setOf_eq]
  constructor
  · intro h; exact h 0 (by decide)
  · intro h i hi
    have : i = 0 := by fin_cases i <;> simp_all
    subst this; exact h

/-- the full-line data are reproduced by `lineInterp`. -/
lemma lineInterp_eq_of_lineUnion (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 2 → Fin n))
    (f : (Fin 2 → Fin n) → F) (y : Fin 2 → Fin n) (hy : y ∈ lineUnion M) :
    lineInterp x M f y = f y := by
  simp only [lineUnion, Set.mem_iUnion] at hy
  obtain ⟨j, z, hjz, hyz⟩ := hy
  have hline : axisLine j y ⊆ M := by
    rw [axisLine_congr' j (z := z) (fun i hi => hyz i hi)]; exact hjz
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · apply lineInterp_col x hx
    simp only [colIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    intro w hw
    exact hline (mem_axisLine0.2 hw)
  · apply lineInterp_row x hx
    simp only [rowIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    intro w hw
    exact hline (mem_axisLine1.2 hw)

/-- Corollary 4.3, first half: extendability of `ϵ`-closed sets. -/
lemma extendable2 (hx : ∀ j, Function.Injective (x j)) (hgood : Lemma42Prop x m)
    (ε : ℝ) (hε : 0 < ε) (hcond : Cond421 ε n m) (M : Set (Fin 2 → Fin n))
    (hM : EpsClosed ε M) : Extendable M (fun j => rsCode (x j) m) := by
  intro f hf
  by_cases hfull : M = Set.univ
  · refine ⟨f, ?_, fun y _ => rfl⟩
    unfold tensorCode
    rw [Submodule.mem_iInf]
    intro i y
    exact hf.2 i y (by rw [hfull]; exact Set.subset_univ _)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ M := by
    by_contra h; push Not at h; exact hfull (Set.eq_univ_of_forall h)
  have hn0 : (0 : ℝ) < n := by have := (z 0).2; exact_mod_cast (by omega : 0 < n)
  have hcnt : ∀ (j : Fin 2) (I : Finset (Fin n)),
      (∀ a ∈ I, Function.update z j a ∈ M) → (I.card : ℝ) < ε * n := by
    intro j I hI
    have hnf : ¬ axisLine j z ⊆ M := fun h => hz (h (fun _ _ => rfl))
    have hlt := (hM j z).resolve_left hnf
    refine lt_of_le_of_lt ?_ hlt
    have hmaps : Set.MapsTo (fun a => Function.update z j a) (↑I) (M ∩ axisLine j z) := by
      intro a ha
      refine ⟨hI a ha, fun k hk => ?_⟩
      simp [Function.update_of_ne hk]
    have hinj : Set.InjOn (fun a => Function.update z j a) (↑I) :=
      fun a _ b _ h => Function.update_injective z j h
    have := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hrow : ((rowIdx M).card : ℝ) < ε * n := by
    refine hcnt 0 _ fun a ha => ?_
    exact (Finset.mem_filter.1 ha).2 _ (by simp)
  have hcol : ((colIdx M).card : ℝ) < ε * n := by
    refine hcnt 1 _ fun a ha => ?_
    exact (Finset.mem_filter.1 ha).2 _ (by simp)
  have hcond' : (⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉ ≤ (m : ℤ) - 1 := hcond
  have hs0 : (0 : ℤ) ≤ ⌈Real.sqrt (2 * ε) * n⌉ := Int.ceil_nonneg (by positivity)
  have hr' : ((rowIdx M).card : ℤ) < ⌈ε * n⌉ := Int.lt_ceil.2 (by exact_mod_cast hrow)
  have hc' : ((colIdx M).card : ℤ) < ⌈ε * n⌉ := Int.lt_ceil.2 (by exact_mod_cast hcol)
  have hI1 : (rowIdx M).card ≤ m := by omega
  have hI2 : (colIdx M).card ≤ m := by omega
  have hG := lineInterp_mem x hx M f hf hI1 hI2
  have hint : ∀ p ∈ sparsePart M, PointInterp x m M p := hgood ε hcond M hM
  choose! c hc0 hc1 using hint
  set S := (Set.toFinite (sparsePart M)).toFinset with hS
  refine ⟨lineInterp x M f + ∑ p ∈ S, ((f p - lineInterp x M f p) / tensorEval x (c p) p) •
    (fun a => tensorEval x (c p) a), ?_, ?_⟩
  · exact Submodule.add_mem _ hG
      (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (tensorEval_mem x (c p)))
  · intro y hy
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hyL : y ∈ lineUnion M
    · rw [lineInterp_eq_of_lineUnion x hx M f y hyL, Finset.sum_eq_zero, add_zero]
      intro p hp
      have hp' : p ∈ sparsePart M := by simpa [hS] using hp
      rw [hc1 p hp' y hy (fun h => hp'.2 (h ▸ hyL)), mul_zero]
    · have hyS : y ∈ sparsePart M := ⟨hy, hyL⟩
      rw [Finset.sum_eq_single y]
      · rw [div_mul_cancel₀ _ (hc0 y hyS)]; ring
      · intro p hp hpy
        rw [hc1 p (by simpa [hS] using hp) y hy (Ne.symm hpy), mul_zero]
      · intro h; exact absurd (by simpa [hS] using hyS) h

end Ext2

section KP

variable {K : Type} [Field K]

/-- a word of `Σ_{ℓ ⊆ M} C_ℓ` splits into directional parts supported on full lines of `M`. -/
lemma decomp_of_mem_lineSum {D n : ℕ} (M : Set (Fin D → Fin n))
    (C : Fin D → Submodule K (Fin n → K)) (w : (Fin D → Fin n) → K) (hw : w ∈ lineSum M C) :
    ∃ a : Fin D → ((Fin D → Fin n) → K), (∀ i, a i ∈ axisCode (C i) i) ∧
      (∀ i y, a i y ≠ 0 → axisLine i y ⊆ M) ∧ w = ∑ i, a i := by
  let P : ((Fin D → Fin n) → K) → Prop := fun v => ∃ a : Fin D → ((Fin D → Fin n) → K),
    (∀ i, a i ∈ axisCode (C i) i) ∧ (∀ i y, a i y ≠ 0 → axisLine i y ⊆ M) ∧ v = ∑ i, a i
  have hzero : P 0 := ⟨0, fun i => Submodule.zero_mem _, fun i y h => absurd rfl h, by simp⟩
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    rintro u v ⟨a, ha1, ha2, rfl⟩ ⟨b, hb1, hb2, rfl⟩
    refine ⟨a + b, fun i => Submodule.add_mem _ (ha1 i) (hb1 i), fun i y h => ?_, ?_⟩
    · simp only [Pi.add_apply] at h
      by_cases hay : a i y = 0
      · rw [hay, zero_add] at h; exact hb2 i y h
      · exact ha2 i y hay
    · rw [← Finset.sum_add_distrib]; rfl
  have hbase : ∀ (i : Fin D) (z : Fin D → Fin n), axisLine i z ⊆ M →
      ∀ v ∈ lineCode (C i) i z, P v := by
    intro i z hz v hv
    refine ⟨Pi.single i v, fun j => ?_, fun j y h => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; exact lineCode_le_axisCode _ _ _ hv
      · rw [Pi.single_eq_of_ne hj]; exact Submodule.zero_mem _
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same] at h
        have hyz : y ∈ axisLine j z := by
          by_contra hc; exact h (hv.1 y hc)
        rw [axisLine_congr' j (fun k hk => hyz k hk)]; exact hz
      · rw [Pi.single_eq_of_ne hj] at h; exact absurd rfl h
    · rw [Finset.sum_pi_single']; simp
  show P w
  unfold lineSum at hw
  refine Submodule.iSup_induction (motive := P) _ hw (fun i v hv => ?_) hzero hadd
  refine Submodule.iSup_induction (motive := P) _ hv (fun z v hv => ?_) hzero hadd
  refine Submodule.iSup_induction (motive := P) _ hv (fun hz v hv => ?_) hzero hadd
  exact hbase i z hz v hv


lemma fin2_other (i : Fin 2) : i + 1 ≠ i ∧ ∀ j : Fin 2, j = i ∨ j = i + 1 := by
  revert i; decide

lemma fiber_card_two {n : ℕ} (i k : Fin 2) (hik : k ≠ i) (hall : ∀ j : Fin 2, j = i ∨ j = k)
    (v : Fin n) : (univ.filter (fun y : Fin 2 → Fin n => y k = v)).card = n := by
  have h : (univ.filter (fun y : Fin 2 → Fin n => y k = v)).card = (univ : Finset (Fin n)).card := by
    refine Finset.card_bij' (fun y _ => y i) (fun r _ => Function.update (fun _ => v) i r)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Function.update_of_ne hik]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      funext j
      rcases hall j with rfl | rfl
      · simp
      · rw [Function.update_of_ne hik, hy]
    · intro r _; simp
  rw [h, Finset.card_univ, Fintype.card_fin]

lemma lineWeight_mul_le {n : ℕ} (M : Set (Fin 2 → Fin n)) (w : (Fin 2 → Fin n) → K) (i : Fin 2)
    (hw : ∀ y, w y ≠ 0 → axisLine i y ⊆ M) : lineWeight w i * n ≤ M.ncard := by
  obtain ⟨hki, hall⟩ := fin2_other i
  set k := i + 1
  set V := univ.filter (fun v : Fin n => ∃ y : Fin 2 → Fin n, y k = v ∧ w y ≠ 0) with hV
  have h1 : lineWeight w i ≤ V.card := by
    unfold lineWeight
    have hsub : {ℓ : Set (Fin 2 → Fin n) | ∃ x, ℓ = axisLine i x ∧ ∃ y ∈ ℓ, w y ≠ 0} ⊆
        (fun v : Fin n => axisLine i (fun _ => v)) '' (↑V : Set (Fin n)) := by
      rintro ℓ ⟨x, rfl, y, hy, hwy⟩
      refine ⟨y k, ?_, ?_⟩
      · simp only [hV, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨y, rfl, hwy⟩
      · simp only
        apply axisLine_congr'
        intro j hj
        rcases hall j with rfl | rfl
        · exact absurd rfl hj
        · exact hy k hki
    calc _ ≤ ((fun v : Fin n => axisLine i (fun _ => v)) '' (↑V : Set (Fin n))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (↑V : Set (Fin n)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = V.card := Set.ncard_coe_finset _
  set T := univ.filter (fun y : Fin 2 → Fin n => y k ∈ V) with hT
  have h2 : V.card * n = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := T) (f := fun y => y k) (t := V)
      (fun y hy => by simpa [hT] using hy)]
    rw [Finset.sum_const_nat]
    intro v hv
    have : T.filter (fun y => y k = v) = univ.filter (fun y : Fin 2 → Fin n => y k = v) := by
      ext y
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hv, h⟩
    rw [this, fiber_card_two i k hki hall v]
  have h3 : (↑T : Set (Fin 2 → Fin n)) ⊆ M := by
    intro y hy
    simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hV,
      Finset.mem_filter] at hy
    obtain ⟨y0, hy0, hwy0⟩ := hy
    apply hw y0 hwy0
    intro j hj
    rcases hall j with rfl | rfl
    · exact absurd rfl hj
    · exact hy0.symm
  have h4 : T.card ≤ M.ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard h3 (Set.toFinite _)
  calc lineWeight w i * n ≤ V.card * n := Nat.mul_le_mul_right _ h1
    _ = T.card := h2
    _ ≤ M.ncard := h4

end KP

section Closure

variable {n : ℕ}

/-- number of points of `S` on the direction-`j` line through `y`. -/
noncomputable def rc (S : Finset (Fin 2 → Fin n)) (j : Fin 2) (y : Fin 2 → Fin n) : ℕ :=
  (S.filter (fun z => z (j + 1) = y (j + 1))).card

/-- the closure of `S` (proof of [KP25, Lemma 18] for `D = 2`). -/
def clo (S : Finset (Fin 2 → Fin n)) (e : ℝ) : Set (Fin 2 → Fin n) :=
  {y | y ∈ S ∨ (∃ j, e ≤ (rc S j y : ℝ)) ∨ e ^ 2 ≤ (S.card : ℝ)}

lemma fin2_add_two (j : Fin 2) : j + 1 + 1 = j := by revert j; decide

lemma sum_fiber_le (S : Finset (Fin 2 → Fin n)) (j : Fin 2) (Q : Finset (Fin 2 → Fin n))
    (hQ : Set.InjOn (fun y : Fin 2 → Fin n => y j) (↑Q : Set (Fin 2 → Fin n))) :
    ∑ y ∈ Q, (S.filter (fun z => z j = y j)).card ≤ S.card := by
  rw [← Finset.sum_image (f := fun v : Fin n => (S.filter (fun z : Fin 2 → Fin n => z j = v)).card) hQ]
  calc _ ≤ ∑ v : Fin n, (S.filter (fun z => z j = v)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = S.card := (Finset.card_eq_sum_card_fiberwise (s := S)
        (f := fun z : Fin 2 → Fin n => z j) (t := univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm

lemma clo_epsClosed (S : Finset (Fin 2 → Fin n)) (ε : ℝ) (hε : 0 < ε) (hn : 0 < n) :
    EpsClosed ε (clo S (ε * n / 4)) := by
  set e := ε * n / 4 with he
  have he0 : 0 < e := by positivity
  intro j z
  by_cases hsub : axisLine j z ⊆ clo S e
  · left; exact hsub
  right
  obtain ⟨hkj, hall⟩ := fin2_other j
  set k := j + 1 with hk
  have hkk : k + 1 = j := fin2_add_two j
  have hS2 : (S.card : ℝ) < e ^ 2 := by
    by_contra h; push Not at h
    exact hsub fun y _ => Or.inr (Or.inr h)
  have hline : ∀ y, y ∈ axisLine j z ↔ y k = z k := by
    intro y
    constructor
    · intro hy; exact hy k hkj
    · intro hy i hi
      rcases hall i with rfl | rfl
      · exact absurd rfl hi
      · exact hy
  -- the own count is small
  have hR : ((S.filter (fun w => w k = z k)).card : ℝ) < e := by
    by_contra h; push Not at h
    apply hsub
    intro y hy
    refine Or.inr (Or.inl ⟨j, ?_⟩)
    unfold rc
    rw [← hk, (hline y).1 hy]
    exact h
  -- the cross count is small
  set Q := univ.filter (fun y : Fin 2 → Fin n => y k = z k ∧ e ≤ (rc S k y : ℝ)) with hQ
  have hQinj : Set.InjOn (fun y : Fin 2 → Fin n => y j) (↑Q : Set (Fin 2 → Fin n)) := by
    intro y hy y' hy' h
    simp only [hQ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
    funext i
    rcases hall i with rfl | rfl
    · exact h
    · rw [hy.1, hy'.1]
  have hQc : (Q.card : ℝ) < e := by
    have h1 := sum_fiber_le S j Q hQinj
    have h2 : (Q.card : ℝ) * e ≤ ∑ y ∈ Q, ((S.filter (fun z => z j = y j)).card : ℝ) := by
      rw [show (Q.card : ℝ) * e = ∑ _y ∈ Q, e by rw [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun y hy => ?_
      simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have := hy.2
      unfold rc at this
      rw [hkk] at this
      exact this
    have h3 : (∑ y ∈ Q, ((S.filter (fun z => z j = y j)).card : ℝ)) ≤ S.card := by
      exact_mod_cast h1
    by_contra hc; push Not at hc
    have : e * e ≤ (S.card : ℝ) := by nlinarith
    nlinarith
  -- conclude
  have hsub2 : clo S e ∩ axisLine j z ⊆
      ↑(S.filter (fun w => w k = z k)) ∪ ↑Q := by
    intro y ⟨hyc, hyl⟩
    have hyk := (hline y).1 hyl
    rcases hyc with hyS | ⟨i, hi⟩ | hbig
    · left; simp [hyS, hyk]
    · rcases hall i with rfl | rfl
      · exfalso
        unfold rc at hi
        rw [← hk, hyk] at hi
        linarith
      · right
        simp only [hQ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨hyk, hi⟩
    · exfalso; linarith
  calc ((clo S e ∩ axisLine j z).ncard : ℝ)
      ≤ ((↑(S.filter (fun w => w k = z k)) ∪ (↑Q : Set (Fin 2 → Fin n))).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub2 (Set.toFinite _)
    _ ≤ ((S.filter (fun w => w k = z k)).card : ℝ) + Q.card := by
        have := Set.ncard_union_le (↑(S.filter (fun w => w k = z k)) : Set (Fin 2 → Fin n)) ↑Q
        rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
        exact_mod_cast this
    _ < e + e := add_lt_add hR hQc
    _ ≤ ε * n := by rw [he]; linarith


lemma card_filter_mem (k : Fin 2) (B : Finset (Fin n)) :
    (univ.filter (fun y : Fin 2 → Fin n => y k ∈ B)).card = B.card * n := by
  obtain ⟨hik, hall⟩ := fin2_other k
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun y : Fin 2 → Fin n => y k ∈ B))
    (f := fun y => y k) (t := B) (fun y hy => by simpa using hy)]
  rw [Finset.sum_const_nat]
  intro v hv
  have : (univ.filter (fun y : Fin 2 → Fin n => y k ∈ B)).filter (fun y => y k = v) =
      univ.filter (fun y : Fin 2 → Fin n => y k = v) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hv, h⟩
  rw [this, fiber_card_two (k + 1) k (Ne.symm hik) (fun j => (hall j).symm) v]

lemma sum_fiber_le' (S : Finset (Fin 2 → Fin n)) (k : Fin 2) (B : Finset (Fin n)) :
    ∑ v ∈ B, (S.filter (fun z => z k = v)).card ≤ S.card := by
  calc _ ≤ ∑ v : Fin n, (S.filter (fun z => z k = v)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = S.card := (Finset.card_eq_sum_card_fiberwise (s := S)
        (f := fun z : Fin 2 → Fin n => z k) (t := univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm

lemma clo_card (S : Finset (Fin 2 → Fin n)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 0 < n) :
    ((clo S (ε * n / 4)).ncard : ℝ) ≤ 25 * S.card / ε ^ 2 := by
  set e := ε * n / 4 with he
  have he0 : 0 < e := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  by_cases hbig : e ^ 2 ≤ (S.card : ℝ)
  · have huniv : clo S e = Set.univ := by
      ext y; simp only [clo, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Or.inr (Or.inr hbig)
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    have h1 : (n : ℝ) ^ 2 = 16 * e ^ 2 / ε ^ 2 := by
      rw [he]; field_simp; ring
    rw [h1, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  push Not at hbig
  -- the line parts
  have hA : ∀ j : Fin 2, ({y | e ≤ (rc S j y : ℝ)} : Set (Fin 2 → Fin n)).ncard * e ≤
      (S.card : ℝ) * n := by
    intro j
    set k := j + 1
    set B := univ.filter (fun v : Fin n => e ≤ ((S.filter (fun z => z k = v)).card : ℝ)) with hB
    have hset : ({y | e ≤ (rc S j y : ℝ)} : Set (Fin 2 → Fin n)) =
        ↑(univ.filter (fun y : Fin 2 → Fin n => y k ∈ B)) := by
      ext y
      simp only [rc, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and, hB,
        Finset.mem_filter]
      rfl
    rw [hset, Set.ncard_coe_finset, card_filter_mem]
    have h1 : (B.card : ℝ) * e ≤ S.card := by
      have h2 := sum_fiber_le' S k B
      calc (B.card : ℝ) * e = ∑ _v ∈ B, e := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B, ((S.filter (fun z => z k = v)).card : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact hv
        _ ≤ S.card := by exact_mod_cast h2
    push_cast
    nlinarith
  have hsub : clo S e ⊆ (↑S ∪ {y | e ≤ (rc S 0 y : ℝ)}) ∪ {y | e ≤ (rc S 1 y : ℝ)} := by
    intro y hy
    rcases hy with hyS | ⟨i, hi⟩ | hb
    · left; left; exact hyS
    · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · left; right; exact hi
      · right; exact hi
    · exfalso; linarith
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hu1 := Set.ncard_union_le (↑S ∪ {y | e ≤ (rc S 0 y : ℝ)} : Set (Fin 2 → Fin n))
    {y | e ≤ (rc S 1 y : ℝ)}
  have hu2 := Set.ncard_union_le (↑S : Set (Fin 2 → Fin n)) {y | e ≤ (rc S 0 y : ℝ)}
  rw [Set.ncard_coe_finset] at hu2
  have htot : ((clo S e).ncard : ℝ) ≤ S.card +
      (({y | e ≤ (rc S 0 y : ℝ)} : Set (Fin 2 → Fin n)).ncard : ℝ) +
      (({y | e ≤ (rc S 1 y : ℝ)} : Set (Fin 2 → Fin n)).ncard : ℝ) := by
    have : (clo S e).ncard ≤ S.card + ({y | e ≤ (rc S 0 y : ℝ)} : Set (Fin 2 → Fin n)).ncard +
        ({y | e ≤ (rc S 1 y : ℝ)} : Set (Fin 2 → Fin n)).ncard := by omega
    exact_mod_cast this
  have hA0 := hA 0
  have hA1 := hA 1
  have ha0 : (({y | e ≤ (rc S 0 y : ℝ)} : Set (Fin 2 → Fin n)).ncard : ℝ) ≤ 4 * S.card / ε := by
    rw [le_div_iff₀ hε]
    rw [he] at hA0
    nlinarith
  have ha1 : (({y | e ≤ (rc S 1 y : ℝ)} : Set (Fin 2 → Fin n)).ncard : ℝ) ≤ 4 * S.card / ε := by
    rw [le_div_iff₀ hε]
    rw [he] at hA1
    nlinarith
  have hfin : (S.card : ℝ) + 4 * S.card / ε + 4 * S.card / ε ≤ 25 * S.card / ε ^ 2 := by
    rw [show (S.card : ℝ) + 4 * S.card / ε + 4 * S.card / ε =
        (S.card * ε ^ 2 + 8 * S.card * ε) / ε ^ 2 by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith

end Closure

section Final

variable {K : Type} [Field K]

/-- [KP25, Lemma 19] for `D = 2`: inner-generation of all `ϵ`-closed sets gives product
expansion with `γ(ϵ, 2) = ϵ²/(2(2²+1)²)`. -/
lemma kp_two {n : ℕ} (hn : 0 < n) (C : Fin 2 → Submodule K (Fin n → K)) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (h : ∀ M : Set (Fin 2 → Fin n), EpsClosed ε M → InnerGenerated M C) :
    IsProductExpanding (ε ^ 2 / (2 * (2 ^ 2 + 1) ^ 2)) C := by
  intro w hw
  set S := univ.filter (fun y : Fin 2 → Fin n => w y ≠ 0) with hS
  set M' := clo S (ε * n / 4) with hM'
  have hcl := clo_epsClosed S ε hε0 hn
  have hsupp : ∀ y, y ∉ M' → w y = 0 := by
    intro y hy; by_contra hne
    exact hy (Or.inl (by simp [hS, hne]))
  have hls := h M' hcl w hw hsupp
  obtain ⟨a, ha1, ha2, ha3⟩ := decomp_of_mem_lineSum M' C w hls
  refine ⟨a, ha1, ha3, ?_⟩
  have hlw : ∀ i, (lineWeight (a i) i : ℝ) * n ≤ M'.ncard := fun i => by
    exact_mod_cast lineWeight_mul_le M' (a i) i (ha2 i)
  have hcard := clo_card S ε hε0 hε1 hn
  have hhw : hammingWeight w = S.card := by
    unfold hammingWeight
    rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [hS]
  rw [hhw, Fin.sum_univ_two]
  have h0 := hlw 0
  have h1 := hlw 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM'r : (M'.ncard : ℝ) ≤ 25 * S.card / ε ^ 2 := hcard
  have hε2 : 0 < ε ^ 2 := by positivity
  have key : ε ^ 2 * (M'.ncard : ℝ) ≤ 25 * S.card := by
    rw [le_div_iff₀ hε2] at hM'r; linarith
  have hlw0 : (0 : ℝ) ≤ lineWeight (a 0) 0 := Nat.cast_nonneg _
  have hlw1 : (0 : ℝ) ≤ lineWeight (a 1) 1 := Nat.cast_nonneg _
  have : ε ^ 2 / (2 * (2 ^ 2 + 1) ^ 2) * n * ((lineWeight (a 0) 0 : ℝ) + lineWeight (a 1) 1) =
      ε ^ 2 / 50 * ((lineWeight (a 0) 0 : ℝ) * n + (lineWeight (a 1) 1 : ℝ) * n) := by ring
  rw [this]
  have h2 : ε ^ 2 / 50 * ((lineWeight (a 0) 0 : ℝ) * n + (lineWeight (a 1) 1 : ℝ) * n) ≤
      ε ^ 2 / 50 * (2 * M'.ncard) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  calc _ ≤ ε ^ 2 / 50 * (2 * M'.ncard) := h2
    _ = (ε ^ 2 * M'.ncard) / 25 := by ring
    _ ≤ 25 * S.card / 25 := by apply div_le_div_of_nonneg_right key (by norm_num)
    _ = S.card := by ring

/-- the check-product code of zero codes is zero. -/
lemma checkProduct_bot_eq {D n : ℕ} (w : (Fin D → Fin n) → K)
    (hw : w ∈ checkProduct (fun _ : Fin D => (⊥ : Submodule K (Fin n → K)))) : w = 0 := by
  unfold checkProduct at hw
  refine Submodule.iSup_induction (motive := fun v => v = 0) _ hw (fun i v hv => ?_) rfl
    (fun u v hu hv => by rw [hu, hv, add_zero])
  funext y
  have h1 := hv y
  rw [Submodule.mem_bot] at h1
  have h2 := congrFun h1 (y i)
  simpa [restrictLine] using h2

lemma isProductExpanding_bot {D n : ℕ} (ν : ℝ) :
    IsProductExpanding ν (fun _ : Fin D => (⊥ : Submodule K (Fin n → K))) := by
  intro w hw
  have hw0 := checkProduct_bot_eq w hw
  refine ⟨0, fun i => Submodule.zero_mem _, by rw [hw0]; simp, ?_⟩
  have : ∀ i, lineWeight (0 : (Fin D → Fin n) → K) i = 0 := by
    intro i
    unfold lineWeight
    have : {ℓ : Set (Fin D → Fin n) | ∃ x, ℓ = axisLine i x ∧
        ∃ y ∈ ℓ, (0 : (Fin D → Fin n) → K) y ≠ 0} = ∅ := by
      ext ℓ; simp
    rw [this, Set.ncard_empty]
  simp only [Pi.zero_apply, this, Nat.cast_zero, Finset.sum_const_zero, mul_zero]
  exact Nat.cast_nonneg _

end Final

/-- the dual of a Reed–Solomon code of dimension `m ≥ n` on distinct points is zero. -/
lemma dual_rs_eq_bot {n m : ℕ} (v : Fin n → F) (hv : Function.Injective v) (hmn : n ≤ m) :
    GoodQLTC.dualCode (rsCode v m) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  funext b
  have hmem : (fun a => (Lagrange.basis univ v b).eval (v a)) ∈ rsCode v m := by
    apply rs_eval_mem
    rw [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ b), Finset.card_univ,
      Fintype.card_fin]
    have := b.2; omega
  have h := hy _ hmem
  have hsum : (fun a => (Lagrange.basis univ v b).eval (v a)) ⬝ᵥ y = y b := by
    show ∑ a, (Lagrange.basis univ v b).eval (v a) * y a = y b
    rw [Finset.sum_eq_single b]
    · rw [Lagrange.eval_basis_self hv.injOn (Finset.mem_univ b), one_mul]
    · intro a _ hab
      rw [Lagrange.eval_basis_of_ne (Ne.symm hab) (Finset.mem_univ a), zero_mul]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum] at h
  simpa using h

end W3A17C

open TransvCZAlmostGood
open RandProdExp.TwoSided in
/-- Corollary 4.3: for evaluation sets as in Lemma 4.2 and `ϵ` satisfying (4.21), every `ϵ`-closed
`M ⊆ [n]^2` is extendable for `C_1 ⊗ C_2`, and `ρ(C_1^⊥, C_2^⊥) ≥ ϵ^2 / (2(2^2+1)^2)` (eq. (4.25)). -/
theorem solution {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (x : Fin 2 → Fin n → F) (hx : ∀ j, Function.Injective (x j)) (hgood : Lemma42Prop x m)
    (ε : ℝ) (hε : 0 < ε) (hcond : Cond421 ε n m) :
    (∀ M : Set (Fin 2 → Fin n), EpsClosed ε M → Extendable M (fun j => rsCode (x j) m)) ∧
      IsProductExpanding (ε ^ 2 / (2 * (2 ^ 2 + 1) ^ 2))
        (fun j => GoodQLTC.dualCode (rsCode (x j) m)) := by
  have hext := fun M hM => W3A17C.extendable2 x hx hgood ε hε hcond M hM
  refine ⟨hext, ?_⟩
  by_cases hmn : n ≤ m
  · have h : (fun j => GoodQLTC.dualCode (rsCode (x j) m)) =
        (fun _ : Fin 2 => (⊥ : Submodule F (Fin n → F))) := by
      funext j; exact W3A17C.dual_rs_eq_bot (x j) (hx j) hmn
    rw [h]
    exact W3A17C.isProductExpanding_bot _
  push Not at hmn
  have hn1 : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcond' : (⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉ ≤ (m : ℤ) - 1 := hcond
  have hs1 : (1 : ℤ) ≤ ⌈Real.sqrt (2 * ε) * n⌉ := by
    rw [Int.one_le_ceil_iff]; positivity
  have he1 : (1 : ℤ) ≤ ⌈ε * n⌉ := by
    rw [Int.one_le_ceil_iff]; positivity
  have hn2 : 2 ≤ n := by omega
  have hε1 : ε ≤ 1 := by
    have h2 : 2 * ⌈ε * n⌉ ≤ (m : ℤ) - 1 := by omega
    have h3 : ε * n ≤ (⌈ε * n⌉ : ℝ) := Int.le_ceil _
    have h4 : (2 * ⌈ε * n⌉ : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h2
    have h5 : (m : ℝ) < n := by exact_mod_cast hmn
    nlinarith
  apply W3A17C.kp_two hn1 _ ε hε hε1
  intro M hM
  have hT := RandProdExp.TwoSided.lemma_4_5 2 n (by norm_num) hn2 (fun j => rsCode (x j) m) M
  exact (hT.out 0 1).1 (hext M hM)
