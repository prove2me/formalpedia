-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.tendsto_eLpNorm_one_tensorSquareExtension_min_partialSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:44:16.321807+00:00
-- url     : https://prove2.me/submissions/e3e72bef-c928-4eac-b28d-8075b344622a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_6d.hex_c0.Thm_Auto_aux_inductPositiveTerms_memW0Min
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution
    {k : ℕ} (M : ℤ → MKernel k) (G : ℕ → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ)
    (hM : ∀ j, MemW0 (M j))
    (hM_nonneg : ∀ j x, 0 ≤ M j x)
    (hG : ∀ n j, MemW0 (G n j))
    (hG_nonneg : ∀ n j x, 0 ≤ G n j x)
    (hG_sum : ∀ j x, Summable (fun n => G n j x))
    (hM_le : ∀ j x, M j x ≤ ∑' n, G n j x)
    (hphi : ∀ j, MemW0 (phi j))
    (J : {J : ℕ // 0 < J}) :
    Tendsto (fun N : ℕ => eLpNorm
      (fun y =>
        (∑ j ∈ Finset.range J.1,
          tensorSquareExtension (k + 1) (by omega) (Fin.last k)
            (fun x => min (M (j : ℤ) x)
              (∑ n ∈ Finset.range N, G n (j : ℤ) x))
            (phi (j : ℤ)) y) -
          ∑ j ∈ Finset.range J.1,
            tensorSquareExtension (k + 1) (by omega) (Fin.last k)
              (M (j : ℤ)) (phi (j : ℤ)) y) 1 volume) atTop (nhds 0) := by
  classical
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k + 1))
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector (k + 1) × RealVector (k + 1))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let P : ℕ → (RealVector (k + 1) × RealVector (k + 1)) → ℝ := fun N y =>
    ∑ j ∈ Finset.range J.1,
      tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => min (M (j : ℤ) x)
          (∑ n ∈ Finset.range N, G n (j : ℤ) x))
        (phi (j : ℤ)) y
  let T : (RealVector (k + 1) × RealVector (k + 1)) → ℝ := fun y =>
    ∑ j ∈ Finset.range J.1,
      tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (M (j : ℤ)) (phi (j : ℤ)) y
  let B : (RealVector (k + 1) × RealVector (k + 1)) → ℝ := fun y =>
    ∑ j ∈ Finset.range J.1,
      tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (M (j : ℤ)) (fun t => |phi (j : ℤ) t|) y
  have hP_mem (N : ℕ) (j : ℕ) (hj : j ∈ Finset.range J.1) : MemW0
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => min (M (j : ℤ) x)
          (∑ n ∈ Finset.range N, G n (j : ℤ) x))
        (phi (j : ℤ))) := by
    apply positivityM_memW0 (k + 1) (k + 1) (by omega) (by omega)
      (Fin.last k)
    · apply memW0Min (hM (j : ℤ))
      apply aux_memW0_finset_sum
      intro n _
      exact hG n (j : ℤ)
    · intro x
      apply le_min (hM_nonneg (j : ℤ) x)
      apply Finset.sum_nonneg
      intro n _
      exact hG_nonneg n (j : ℤ) x
    · exact hphi (j : ℤ)
  have hB_mem : MemW0 B := by
    dsimp [B]
    apply aux_memW0_finset_sum
    intro j hj
    apply positivityM_memW0 (k + 1) (k + 1) (by omega) (by omega)
      (Fin.last k) (M (j : ℤ)) (hM (j : ℤ)) (hM_nonneg (j : ℤ))
    exact aux_memW0_abs (hphi (j : ℤ))
  have hB_int : Integrable B volume :=
    aux_memW0_integrable_of_addHaar hB_mem
  have hP_meas : ∀ N : ℕ, AEStronglyMeasurable (P N) volume := by
    intro N
    apply (show MemW0 (P N) from ?_).1.aestronglyMeasurable
    dsimp [P]
    apply aux_memW0_finset_sum
    intro j hj
    exact hP_mem N j hj
  have hbound : ∀ N : ℕ, ∀ᵐ y ∂volume, ‖P N y‖ ≤ B y := by
    intro N
    filter_upwards [] with y
    dsimp [P, B]
    calc
      ‖∑ j ∈ Finset.range J.1,
          tensorSquareExtension (k + 1) (by omega) (Fin.last k)
            (fun x => min (M (j : ℤ) x)
              (∑ n ∈ Finset.range N, G n (j : ℤ) x))
            (phi (j : ℤ)) y‖ ≤
          ∑ j ∈ Finset.range J.1,
            ‖tensorSquareExtension (k + 1) (by omega) (Fin.last k)
              (fun x => min (M (j : ℤ) x)
                (∑ n ∈ Finset.range N, G n (j : ℤ) x))
              (phi (j : ℤ)) y‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J.1,
          tensorSquareExtension (k + 1) (by omega) (Fin.last k)
            (M (j : ℤ)) (fun t => |phi (j : ℤ) t|) y := by
        apply Finset.sum_le_sum
        intro j hj
        have hpartial : 0 ≤ ∑ n ∈ Finset.range N, G n (j : ℤ)
            (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
             aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2) := by
          apply Finset.sum_nonneg
          intro n _
          exact hG_nonneg n (j : ℤ) _
        have hmin_nonneg : 0 ≤ min
            (M (j : ℤ)
              (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
               aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2))
            (∑ n ∈ Finset.range N, G n (j : ℤ)
              (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
               aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2)) :=
          le_min (hM_nonneg (j : ℤ) _) hpartial
        have hmin_le : min
            (M (j : ℤ)
              (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
               aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2))
            (∑ n ∈ Finset.range N, G n (j : ℤ)
              (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
               aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2)) ≤
            M (j : ℤ)
              (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
               aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2) := min_le_left _ _
        simp only [tensorSquareExtension, tensorSquare, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg hmin_nonneg]
        exact mul_le_mul_of_nonneg_right hmin_le
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hlim : ∀ᵐ y ∂volume, Tendsto (fun N : ℕ => P N y) atTop (nhds (T y)) := by
    filter_upwards [] with y
    dsimp [P, T]
    apply tendsto_finsetSum
    intro j hj
    let z : RealVector k × RealVector k :=
      (aux_eraseVector (k + 1) (by omega) (Fin.last k) y.1,
       aux_eraseVector (k + 1) (by omega) (Fin.last k) y.2)
    have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, G n (j : ℤ) z)
        atTop (nhds (∑' n, G n (j : ℤ) z)) :=
      (hG_sum (j : ℤ) z).hasSum.tendsto_sum_nat
    have hbase : Tendsto (fun N : ℕ => min (M (j : ℤ) z)
        (∑ n ∈ Finset.range N, G n (j : ℤ) z)) atTop
        (nhds (M (j : ℤ) z)) := by
      have hconst : Tendsto (fun _ : ℕ => M (j : ℤ) z) atTop
          (nhds (M (j : ℤ) z)) := tendsto_const_nhds
      convert hconst.min hsum using 1; simp [hM_le (j : ℤ) z]
    simpa only [tensorSquareExtension, z] using hbase.mul tendsto_const_nhds
  have hdc := tendsto_lintegral_norm_of_dominated_convergence hP_meas
    hB_int.hasFiniteIntegral hbound hlim
  change Tendsto (fun N : ℕ => eLpNorm (fun y => P N y - T y) 1 volume)
    atTop (nhds 0)
  simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply,
    ← ofReal_norm] using hdc
end Auto.aux_inductPositiveTerms
