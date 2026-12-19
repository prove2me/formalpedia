-- Prove2me | solution 1 for CVQKD.Discrete.canonical_duplicates
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:49:07.719366+00:00
-- url     : https://prove2.me/submissions/bf3a5508-ab64-4e36-8c5b-deec65e73b61

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_f2.hex_18.Thm_CVQKD_Discrete_duplicate_mass
import Theorems.hex_eb.hex_02.Thm_CVQKD_Discrete_duplicate_recover
import Theorems.hex_e9.hex_b8.Thm_CVQKD_Discrete_duplicate_support
import Theorems.hex_f6.hex_08.Thm_CVQKD_Discrete_fiber_action
import Theorems.hex_b1.hex_c3.Thm_CVQKD_Discrete_pairShift_rotation
import Theorems.hex_73.hex_1d.Thm_CVQKD_Discrete_physical_action
import Theorems.hex_9e.hex_5f.Thm_CVQKD_Discrete_unit_rotation
import Theorems.hex_e5.hex_0e.Thm_CVQKD_Invariant_fixed_vector_mem_pairCutoff
import Theorems.hex_f8.hex_28.Thm_CVQKD_Purification_canonicalVector_fixed
import Theorems.hex_a9.hex_03.Thm_CVQKD_Purification_canonicalVector_norm_sq
import Theorems.hex_af.hex_00.Thm_CVQKD_Purification_canonicalVector_separate_supports

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem duplicate_fixed (hn : 0 < n) (v : PhysicalSpace n)
    (hv : ∀ U, passiveAction n U v = v) (m a : ℕ) (U : ModeUnitary n) :
    passiveAction n U (duplicate n m a v) = duplicate n m a v := by
  let R : CanonicalCopy n →L[ℂ] CanonicalCopy n := referenceAction n U
  have he : ∀ x : Joint n (CanonicalCopy n), fiberMap _ R (copyUnit n m a x) =
      copyUnit n m a (fiberMap _ R x) := by
    intro x
    apply lp.ext
    funext d
    exact (unit_rotation _ _ (pairShift_rotation hn U) a m (x d)).symm
  have hw := physical_action n U v
  rw [hv U] at hw
  apply (physicalEveEquiv n).injective
  rw [physical_action,duplicate_map,he]
  unfold copyUnit
  rw [← fiber_action,← hw]
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution (hn : 2 ≤ n) {K q : ℕ}
    {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (m : Fin q) :
    let ψ := canonicalVector n K ρ
    (∀ a : Fin (K+1), duplicate n m a ψ ∈ pairCutoff n (K+q-1)) ∧
    (∑ a : Fin (K+1), ‖duplicate n m a ψ‖^2) ≤ ρ.trace.re ∧
    (∑ a : Fin (K+1), copyUnit n a m (physicalEveEquiv n (duplicate n m a ψ))) =
      physicalEveEquiv n ψ := by
  have ⟨hv,hw⟩ := canonicalVector_separate_supports n K ρ
  exact ⟨fun a => fixed_vector_mem_pairCutoff n hn _ _
    (duplicate_fixed (by omega) _ (canonicalVector_fixed n K hρ) _ _)
    (duplicate_support (by omega) _ hv hw a m (by omega)),
    (duplicate_mass (by omega) K m _).trans_eq (canonicalVector_norm_sq n K hρ),
    duplicate_recover (by omega) _ hw m⟩
