-- Prove2me | solution 1 for CVQKD.Operator.truncatedOperator_cutoff_commutation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:49.331158+00:00
-- url     : https://prove2.me/submissions/00cb3487-a786-413b-9e33-5c5d66e37d5a

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_87.hex_4a.Thm_CVQKD_Operator_integral_coherent_sector_orthogonal_eq_zero
import Theorems.hex_bf.hex_1a.Thm_CVQKD_Operator_truncatedOperator_inner
import Theorems.hex_72.hex_be.Thm_CVQKD_Operator_truncatedOperator_isPositive
import Mathlib.Data.Finsupp.Encodable

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem pairCutoff_inner_map_orthogonal_eq_zero (n K : ℕ)
    (T : PhysicalSpace n →L[ℂ] PhysicalSpace n)
    (hcross : ∀ k ≤ K, ∀ u v : PhysicalSpace n,
      u ∈ pairSector n k → v ∈ (pairSector n k)ᗮ → inner ℂ u (T v) = 0)
    (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ (pairCutoff n K)ᗮ) :
    inner ℂ u (T v) = 0 := by
  obtain ⟨uk, huk, hus⟩ := pairCutoff_decomposition n K u hu
  rw [← hus, sum_inner]
  apply Finset.sum_eq_zero
  intro k hk
  have hkK : k ≤ K := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  exact hcross k hkK _ _ (huk k)
    (Submodule.orthogonal_le (pairSector_le_pairCutoff n K k hkK) hv)

private theorem pairCutoff_commutes_of_sector_orthogonal (n K : ℕ)
    (T : PhysicalSpace n →L[ℂ] PhysicalSpace n) (hT : T.IsSymmetric)
    (hcross : ∀ k ≤ K, ∀ u v : PhysicalSpace n,
      u ∈ pairSector n k → v ∈ (pairSector n k)ᗮ → inner ℂ u (T v) = 0) :
    T ∘L pairCutoffProjection n K = pairCutoffProjection n K ∘L T := by
  let V := pairCutoff n K
  let P := pairCutoffProjection n K
  have hz (u v : PhysicalSpace n) (hu : u ∈ V) (hv : v ∈ Vᗮ) : inner ℂ u (T v) = 0 :=
    pairCutoff_inner_map_orthogonal_eq_zero n K T hcross u v hu hv
  have hleft (u x : PhysicalSpace n) (hu : u ∈ V) : inner ℂ u (T x) = inner ℂ u (T (P x)) := by
    have h := hz u (x - P x) hu (Submodule.sub_starProjection_mem_orthogonal x)
    simpa only [map_sub, inner_sub_right, sub_eq_zero] using h
  have hright (y x : PhysicalSpace n) : inner ℂ y (T (P x)) = inner ℂ (P y) (T (P x)) := by
    have h := hz (P x) (y - P y) (V.starProjection_apply_mem x)
      (Submodule.sub_starProjection_mem_orthogonal y)
    have hs : inner ℂ (T (P x)) (y - P y) = inner ℂ (P x) (T (y - P y)) := hT _ _
    rw [← hs] at h
    have hc := congrArg conj h
    simpa only [inner_conj_symm, map_zero, inner_sub_left, sub_eq_zero] using hc
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y (T (P x)) = inner ℂ y (P (T x))
  calc
    _ = inner ℂ (P y) (T (P x)) := hright y x
    _ = inner ℂ (P y) (T x) := (hleft (P y) x (V.starProjection_apply_mem y)).symm
    _ = inner ℂ y (P (T x)) := V.inner_starProjection_left_eq_right y (T x)

private theorem truncatedOperator_sector_orthogonal (n : ℕ) (hn : 4 ≤ n)
    (k : ℕ) {η : ℝ} (hη : η < 1) (u v : PhysicalSpace n)
    (hu : u ∈ pairSector n k) (hv : v ∈ (pairSector n k)ᗮ) :
    inner ℂ u (truncatedOperator n η v) = 0 := by
  rw [truncatedOperator_inner n (by omega) hη]
  exact integral_coherent_sector_orthogonal_eq_zero n hn k η hη u v hu hv
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη : η < 1) :
    truncatedOperator n η ∘L pairCutoffProjection n K =
      pairCutoffProjection n K ∘L truncatedOperator n η :=
  pairCutoff_commutes_of_sector_orthogonal n K _
    (truncatedOperator_isPositive n (by omega) hη).isSymmetric
    (fun k _ u v hu hv => truncatedOperator_sector_orthogonal n hn k hη u v hu hv)
