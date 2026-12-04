-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.is_theta_at_torsion_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:26:02.784485+00:00
-- url     : https://prove2.me/submissions/6b79c2aa-444d-4a7c-9c76-ca39f35c805e

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Theorems.hex_d5.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_thetaZero_periodLattice_eq
import Theorems.hex_d9.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_cmTheta_eq
import Theorems.hex_6b.hex_1d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_one_sub_cmTheta_eq
import Theorems.hex_5c.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_is_theta_zero_iff
import Theorems.hex_5e.hex_34.Thm_Formalism_L2_Th1_F2_theta_zero_witness_holds
import Theorems.hex_17.hex_06.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_thetaZero_periodLattice_eq
import Theorems.hex_cd.hex_ef.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_thetaZero_periodLattice_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
open Formalism.L2.Th1 (F2.IsLat F2.HasCM)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
theorem _root_.solution (D : D7) (Λ : AddSubgroup ℂ) (hL : F2.IsLat Λ) (hCM : F2.HasCM D.host.d Λ) (t0 : ℂ)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D Λ t0) : GL3Theta.IsTheta0 D.host.d Λ (GL3Theta.th0 Λ t0) := by
  obtain ⟨L, rfl⟩ := hL
  rw [Formalism.L2.GlobalTheoryTheory.is_theta_zero_iff, thetaZero_periodLattice_eq]
  have hd : D.host.d % 8 = 7 := by have := D.host.hyp.2.2.2.1; omega
  obtain ⟨h2, h3, h4⟩ := ht
  have e2 : 2 * t0 / 2 = t0 := by ring
  have h := Formalism.L2.Th1.F2.theta_zero_witness_holds D.host.d L (2 * t0) hd hCM h2
    (by rw [e2, cmTheta_eq]; exact h3) (by rw [e2, one_sub_cmTheta_eq]; exact h4)
  rwa [e2] at h
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
