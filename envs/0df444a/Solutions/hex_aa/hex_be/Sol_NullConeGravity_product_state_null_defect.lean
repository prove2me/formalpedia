-- Prove2me | solution 1 for NullConeGravity.product_state_null_defect
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:41:23.061927+00:00
-- url     : https://prove2.me/submissions/4a8ddc10-03b8-4b72-bc56-a7b1fb577778

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Complex.BigOperators

theorem solution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ι → H) (hq : Orthonormal ℂ q) (x : H) (N : ι → ℂ)
    (mixed : ∀ i, inner ℂ (q i) x = N i) :
    let y := ∑' i, N i • q i
    Summable (fun i => ‖N i‖ ^ 2) ∧
      HasSum (fun i => N i • q i) y ∧
      ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - (∑' i, ‖N i‖ ^ 2) ∧
      (HasSum (fun i => N i • q i) x ↔ ‖x‖ ^ 2 = ∑' i, ‖N i‖ ^ 2) := by
  classical
  intro y
  have hs : Summable (fun i => ‖N i‖ ^ 2) := by
    simpa only [mixed] using hq.inner_products_summable x
  have hv : Summable (fun i => N i • q i) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hq.orthogonalFamily.summable_iff_norm_sq_summable N).mpr hs
  have hy : HasSum (fun i => N i • q i) y := hv.hasSum
  have defect (s : Finset ι) :
      ‖x - ∑ i ∈ s, N i • q i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖N i‖ ^ 2 := by
    have hsquare : ‖∑ i ∈ s, N i • q i‖ ^ 2 = ∑ i ∈ s, ‖N i‖ ^ 2 := by
      simpa only [LinearIsometry.toSpanSingleton_apply] using hq.orthogonalFamily.norm_sum N s
    have hcross : (inner ℂ x (∑ i ∈ s, N i • q i)).re = ∑ i ∈ s, ‖N i‖ ^ 2 := by
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconj : inner ℂ x (q i) = star (N i) := by
        rw [← mixed i]
        exact (inner_conj_symm (𝕜 := ℂ) x (q i)).symm
      rw [inner_smul_right, hconj, Complex.star_def, Complex.mul_conj]
      simp [Complex.sq_norm]
    rw [@norm_sub_sq ℂ, hsquare]
    change ‖x‖ ^ 2 - 2 * (inner ℂ x (∑ i ∈ s, N i • q i)).re + _ = _
    rw [hcross]
    ring
  have hleft :
      Filter.Tendsto (fun s : Finset ι => ‖x - ∑ i ∈ s, N i • q i‖ ^ 2)
        Filter.atTop (nhds (‖x - y‖ ^ 2)) :=
    (tendsto_const_nhds.sub hy).norm.pow 2
  have hright :
      Filter.Tendsto (fun s : Finset ι => ‖x‖ ^ 2 - ∑ i ∈ s, ‖N i‖ ^ 2)
        Filter.atTop (nhds (‖x‖ ^ 2 - (∑' i, ‖N i‖ ^ 2))) :=
    tendsto_const_nhds.sub hs.hasSum
  have hd : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - (∑' i, ‖N i‖ ^ 2) :=
    tendsto_nhds_unique (hleft.congr defect) hright
  refine ⟨hs, hy, hd, ?_⟩
  constructor
  · intro hx
    have hxy : y = x := hy.unique hx
    have hzero : (0 : ℝ) = ‖x‖ ^ 2 - (∑' i, ‖N i‖ ^ 2) := by
      simpa only [hxy, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hd
    exact sub_eq_zero.mp hzero.symm
  · intro hnorm
    have hz : ‖x - y‖ ^ 2 = 0 := by rw [hd, hnorm, sub_self]
    have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    simpa only [hxy] using hy
