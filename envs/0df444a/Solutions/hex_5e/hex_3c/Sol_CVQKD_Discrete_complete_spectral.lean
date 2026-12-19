-- Prove2me | solution 1 for CVQKD.Discrete.complete_spectral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:58.482689+00:00
-- url     : https://prove2.me/submissions/94c3476c-c39a-4e12-b6c6-5b1aedb3e07b

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_1d.hex_a5.Thm_CVQKD_Discrete_spectral_action

noncomputable section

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

theorem solution {ρ : HermitianTC H} (p : I → ℝ) (u : I → H)
    (hu : Orthonormal ℂ u) (ht : HasSum (fun i => p i • rankOneHermitian (u i)) ρ) :
    ∃ (B : Set H) (b : HilbertBasis B ℂ H) (k : I → B),
      Function.Injective k ∧ (∀ i, b (k i) = u i) ∧
        ∀ r, r ∉ Set.range k → operator ρ (b r) = 0 := by
  obtain ⟨B,b,hs,hb⟩ :=
    ((orthonormal_subtype_range hu.linearIndependent.injective).mpr hu).exists_hilbertBasis_extension
  let k := fun i => (⟨u i,hs (Set.mem_range_self i)⟩ : B)
  have he (i : I) : b (k i) = u i := by rw [hb]
  refine ⟨B,b,k,fun i j h => hu.linearIndependent.injective (congrArg Subtype.val h),he,?_⟩
  intro r hr
  have hh (i : I) : inner ℂ (u i) (b r) = 0 := by
    rw [← he i]
    exact b.orthonormal.inner_eq_zero (fun h => hr ⟨i,h⟩)
  have h := spectral_action p u ht (b r)
  simp only [hh,zero_smul,smul_zero] at h
  exact h.unique hasSum_zero
