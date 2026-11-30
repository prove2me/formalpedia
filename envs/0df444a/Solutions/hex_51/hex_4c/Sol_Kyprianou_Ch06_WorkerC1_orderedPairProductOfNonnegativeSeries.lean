-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.orderedPairProductOfNonnegativeSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:17:04.549108+00:00
-- url     : https://prove2.me/submissions/b575af7a-dbe2-4259-998f-e18559f0c08f

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {I J L : Type} [LinearOrder L]
    (x : I → L) (y : J → L) (a : I → Real) (b : J → Real)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsa : Summable a) (hsb : Summable b) :
    (∑' i, a i) * (∑' j, b j) =
      (∑' i, a i * ∑' j, if x i ≤ y j then b j else 0) +
      (∑' j, b j * ∑' i, if y j < x i then a i else 0) := by
  classical
  let f (i : I) (j : J) := if x i ≤ y j then a i*b j else 0
  let g (i : I) (j : J) := if y j < x i then a i*b j else 0
  let h (i : I) (j : J) := a i*b j
  have hsum : Summable (Function.uncurry h) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (ha z.1) (hb z.2))).mpr
    refine ⟨fun i => hsb.mul_left (a i),?_⟩
    change Summable (fun i => ∑' j, a i*b j)
    simp_rw [hsb.tsum_mul_left]
    exact hsa.mul_right _
  have hfn : ∀ i j, 0 ≤ f i j := by intro i j; unfold f; split; exact mul_nonneg (ha i) (hb j); exact le_rfl
  have hgn : ∀ i j, 0 ≤ g i j := by intro i j; unfold g; split; exact mul_nonneg (ha i) (hb j); exact le_rfl
  have hfl : ∀ i j, f i j ≤ h i j := by intro i j; unfold f h; split; exact le_rfl; exact mul_nonneg (ha i) (hb j)
  have hgl : ∀ i j, g i j ≤ h i j := by intro i j; unfold g h; split; exact le_rfl; exact mul_nonneg (ha i) (hb j)
  have hsf : Summable (Function.uncurry f) :=
    Summable.of_nonneg_of_le (fun z => hfn z.1 z.2) (fun z => hfl z.1 z.2) hsum
  have hsg : Summable (Function.uncurry g) :=
    Summable.of_nonneg_of_le (fun z => hgn z.1 z.2) (fun z => hgl z.1 z.2) hsum
  have hsplit (i : I) (j : J) : h i j = f i j + g i j := by
    by_cases hh : x i ≤ y j
    · simp [f,g,h,hh,not_lt.mpr hh]
    · simp [f,g,h,hh,lt_of_not_ge hh]
  have hfs (i : I) : Summable (f i) := Summable.of_nonneg_of_le (hfn i) (hfl i) (hsb.mul_left _)
  have hgs (i : I) : Summable (g i) := Summable.of_nonneg_of_le (hgn i) (hgl i) (hsb.mul_left _)
  have hF (i : I) : (∑' j, f i j) = a i * ∑' j, if x i ≤ y j then b j else 0 := by
    have hs : Summable (fun j => if x i ≤ y j then b j else 0) :=
      Summable.of_nonneg_of_le (fun j => by split <;> simp [hb]) (fun j => by split <;> simp [hb]) hsb
    rw [← hs.tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hh : x i ≤ y j <;> simp [f,hh]
  have hG (j : J) : (∑' i, g i j) = b j * ∑' i, if y j < x i then a i else 0 := by
    have hs : Summable (fun i => if y j < x i then a i else 0) :=
      Summable.of_nonneg_of_le (fun i => by split <;> simp [ha]) (fun i => by split <;> simp [ha]) hsa
    rw [← hs.tsum_mul_left]
    apply tsum_congr
    intro i
    by_cases hh : y j < x i <;> simp [g,hh,mul_comm]
  calc
    (∑' i, a i) * (∑' j, b j) = ∑' i, ∑' j, h i j := by
      simp_rw [h,hsb.tsum_mul_left,hsa.tsum_mul_right]
    _ = ∑' i, ((∑' j, f i j) + ∑' j, g i j) := by
      apply tsum_congr
      intro i
      simp_rw [hsplit i,(hfs i).tsum_add (hgs i)]
    _ = (∑' i, ∑' j, f i j) + (∑' i, ∑' j, g i j) := hsf.prod.tsum_add hsg.prod
    _ = _ := by
      rw [← hsg.tsum_comm]
      simp_rw [hF,hG]
