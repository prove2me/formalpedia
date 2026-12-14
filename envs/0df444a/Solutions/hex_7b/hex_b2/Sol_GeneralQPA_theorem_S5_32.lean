-- Prove2me | solution 1 for GeneralQPA.theorem_S5_32
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T12:47:37.989016+00:00
-- url     : https://prove2.me/submissions/cba1ce12-3839-46fe-8718-97b17c0eabd2

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

open GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace QPA7bbAux

open MixedCloning.Optimal

theorem colSignSum_eq_zero (L : YoungDiagram) (h00 : ((0:ℕ), (0:ℕ)) ∈ L.cells)
    (h10 : ((1:ℕ), (0:ℕ)) ∈ L.cells) :
    ∑ b ∈ Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.2 = c.val.2),
      ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) = 0 := by
  let c0 : Cell L := ⟨(0,0), h00⟩
  let c1 : Cell L := ⟨(1,0), h10⟩
  have hne : c0 ≠ c1 := by
    intro h
    have := congrArg (fun c : Cell L => c.val.1) h
    simp [c0, c1] at this
  have hcol : ∀ c : Cell L, ((Equiv.swap c0 c1) c).val.2 = c.val.2 := by
    intro c
    rcases eq_or_ne c c0 with rfl | h0
    · simp [Equiv.swap_apply_left, c0, c1]
    rcases eq_or_ne c c1 with rfl | h1
    · simp [Equiv.swap_apply_right, c0, c1]
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  refine Finset.sum_involution (fun b _ => b * Equiv.swap c0 c1) ?_ ?_ ?_ ?_
  · intro b _
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  · intro b _ _ h
    have := congrArg (fun f : Equiv.Perm (Cell L) => f c0) h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at this
    exact hne (b.injective this).symm
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    intro c
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hb, hcol]
  · intro b _
    simp [mul_assoc]

theorem youngOperator_row_zero (L : YoungDiagram) (d : ℕ) (z0 : Fin d)
    (h00 : ((0:ℕ), (0:ℕ)) ∈ L.cells) (h10 : ((1:ℕ), (0:ℕ)) ∈ L.cells)
    (j : Cell L → Fin d) :
    youngOperator L d (fun _ => z0) j = 0 := by
  unfold youngOperator
  simp only [Matrix.sum_apply, Matrix.smul_apply, cellPermutation]
  have key : ∀ σ : Equiv.Perm (Cell L),
      ((fun _ : Cell L => z0) = j ∘ σ.symm) ↔ ((fun _ : Cell L => z0) = j) := by
    intro σ
    constructor
    · intro h
      funext c
      have := congrFun h (σ c)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this
    · intro h
      subst h
      rfl
  simp only [key, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_mul, colSignSum_eq_zero L h00 h10, zero_mul]

theorem schurModule_apply_const (L : YoungDiagram) (d : ℕ) (z0 : Fin d)
    (h00 : ((0:ℕ), (0:ℕ)) ∈ L.cells) (h10 : ((1:ℕ), (0:ℕ)) ∈ L.cells)
    (v : schurModule L d) : (v : EuclideanSpace ℂ (Cell L → Fin d)) (fun _ => z0) = 0 := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
  show (Matrix.mulVec (youngOperator L d) (WithLp.ofLp w)) (fun _ => z0) = 0
  simp [Matrix.mulVec, dotProduct, youngOperator_row_zero L d z0 h00 h10]

theorem polynomialRepresentation_eq_zero (L : YoungDiagram) (d : ℕ) (z0 : Fin d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ∀ x y, y ≠ z0 → A x y = 0)
    (h00 : ((0:ℕ), (0:ℕ)) ∈ L.cells) (h10 : ((1:ℕ), (0:ℕ)) ∈ L.cells) :
    polynomialRepresentation L A = 0 := by
  ext v : 1
  simp only [polynomialRepresentation, LinearMap.comp_apply, LinearMap.zero_apply]
  have h : Matrix.toEuclideanLin (cellTensor L A) ((schurModule L d).subtype v) = 0 := by
    ext i
    show ∑ j, cellTensor L A i j * (v : EuclideanSpace ℂ _) j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = fun _ => z0
    · subst hj
      rw [schurModule_apply_const L d z0 h00 h10 v, mul_zero]
    · have : ∃ c, j c ≠ z0 := by
        by_contra hc
        simp only [ne_eq, not_exists, not_not] at hc
        exact hj (funext hc)
      obtain ⟨c, hc⟩ := this
      have : cellTensor L A i j = 0 := Finset.prod_eq_zero (Finset.mem_univ c) (hA _ _ hc)
      rw [this, zero_mul]
  rw [h, map_zero]

theorem repMat_specMat_eq_zero (ς : YD 2) (p : Fin 2 → ℝ) (hp1 : p 1 = 0)
    (h00 : ((0:ℕ), (0:ℕ)) ∈ (toYoungDiagram (polyShift ς)).cells)
    (h10 : ((1:ℕ), (0:ℕ)) ∈ (toYoungDiagram (polyShift ς)).cells) :
    repMat ς (specMat p) = 0 := by
  unfold repMat q
  rw [polynomialRepresentation_eq_zero _ 2 0 (specMat p) ?_ h00 h10, map_zero]
  intro x y hy
  simp only [specMat, Matrix.diagonal_apply]
  split_ifs with hxy
  · subst hxy
    have : x = 1 := by
      fin_cases x
      · exact absurd rfl hy
      · rfl
    simp [this, hp1]
  · rfl

theorem mem_cells_aux (ς : YD 2) (h0 : 1 ≤ ς 0) (h1 : 1 ≤ ς 1) (r : ℕ) (hr : r < 2) :
    ((r, (0:ℕ)) ∈ (toYoungDiagram (polyShift ς)).cells) := by
  have hshift : shiftAmount ς = 0 := by
    simp only [shiftAmount, Fin.sum_univ_two]
    omega
  have hps : ∀ i, polyShift ς i = ς i := by intro i; simp [polyShift, hshift]
  simp only [toYoungDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨hr, ?_⟩, ?_⟩
  · have := Finset.le_sup (f := fun i : Fin 2 => (polyShift ς i).toNat) (Finset.mem_univ 0)
    simp only [hps] at this ⊢
    omega
  · intro i _
    fin_cases i <;> simp [hps] <;> omega

theorem trace_zero_of (ς : YD 2) (h0 : 1 ≤ ς 0) (h1 : 1 ≤ ς 1) :
    (repMat ς (specMat ![1, 0])).trace.re = 0 := by
  rw [repMat_specMat_eq_zero ς ![1, 0] (by simp) (mem_cells_aux ς h0 h1 0 (by norm_num))
    (mem_cells_aux ς h0 h1 1 (by norm_num))]
  simp

theorem hp_aux : IsSortedSpectrum (![1, 0] : Fin 2 → ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

theorem hk_aux : IsNondegAt (![1, 0] : Fin 2 → ℝ) 0 := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · simp

theorem hς_aux : IsPartitionOf 3 (![2, 1] : YD 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

end QPA7bbAux

theorem solution : ¬ (∀ {d n : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (hk : IsNondegAt p k) (ς : YD d) (hς : IsPartitionOf n ς),
    let Clt : ℝ := ∑ i ∈ Finset.univ.filter (· < k), p i / (p i - p k)
    let Cge : ℝ := ∑ i ∈ Finset.univ.filter (k < ·), p i / (p k - p i)
    let gapAbove : ℝ := if h : 0 < k.val then ((ς ⟨k.val - 1, by omega⟩ - ς k : ℤ) : ℝ) else 0
    let gapBelow : ℝ := if h : k.val + 1 < d then ((ς k - ς (nextRow k h) : ℤ) : ℝ) else 0
    (∀ m : ℕ, 1 ≤ m → (k.val + 1 < d → (m : ℝ) ≤ gapBelow) →
      (0 < k.val → 0 ≤ gapAbove + 2 - Clt) → (k.val + 1 < d → 0 ≤ gapBelow - Cge) →
      (if 0 < k.val then rising (gapAbove + 2 - Clt) m / rising (gapAbove + 2) m else 1) *
          (if k.val + 1 < d then falling (gapBelow - Cge) m / falling gapBelow m else 1) ≤
        sectorUtilityAll ς (fun i => ς i - (m : ℤ) * unitVec k i) m k p) ∧
    (∀ mv : Fin d → ℕ, (∀ (i : Fin d) (h : i.val + 1 < d), (mv i : ℤ) ≤ ς i - ς (nextRow i h)) →
      mv k < ∑ i, mv i →
      (0 < ∑ i ∈ Finset.univ.filter (· < k), mv i → 0 < gapAbove) →
      let mm : ℝ := ∑ i, mv i
      let mlt : ℕ := ∑ i ∈ Finset.univ.filter (· < k), mv i
      let mgt : ℕ := ∑ i ∈ Finset.univ.filter (k < ·), mv i
      sectorUtilityAll ς (fun i => ς i - mv i) (∑ i, mv i) k p ≤
        (mm * mlt * ((mlt : ℝ) - 1 + Clt) / gapAbove) ^ mlt *
          (mm * mgt * (2 * (mgt : ℝ) - 1 + Cge) / (gapBelow + mgt + 1)) ^ mgt)) := by
  intro H
  have h := (H (![1, 0] : Fin 2 → ℝ) QPA7bbAux.hp_aux (0 : Fin 2) QPA7bbAux.hk_aux
    (![2, 1] : YD 2) QPA7bbAux.hς_aux).1 1 le_rfl
    (fun _ => by norm_num [nextRow])
    (fun h => absurd h (by simp))
    (fun _ => by norm_num [nextRow, Finset.sum_filter, Fin.sum_univ_two])
  have htr := QPA7bbAux.trace_zero_of (![2, 1] : YD 2) (by simp) (by simp)
  simp only [sectorUtilityAll, htr, div_zero] at h
  norm_num [nextRow, GeneralQPA.falling, Finset.sum_filter, Fin.sum_univ_two] at h
