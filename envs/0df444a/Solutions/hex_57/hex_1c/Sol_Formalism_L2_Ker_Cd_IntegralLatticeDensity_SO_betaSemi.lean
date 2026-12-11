-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO.betaSemi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T20:59:59.692334+00:00
-- url     : https://prove2.me/submissions/2d4e9e60-8799-45c2-b799-b909a98ddf5b

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_8f.hex_77.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Family
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Theorems.hex_cd.hex_43.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_theta_eq
import Theorems.hex_57.hex_b5.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_lamMM_smul
import Theorems.hex_a5.hex_e0.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_selfDual
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ed.hex_7a.Thm_Formalism_L2_Th1_H_quadMultiplierSemicharacter
import Theorems.hex_b5.hex_37.Thm_Formalism_L2_Th1_H_standardFormBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    IsSemiChar (stdH B.L (Fin 4 × D.what₂.Tau))
      (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM))
      (alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau))) := by
  refine (quadMultiplierSemicharacter _ _ (standardFormBasic _ _).2.1 1 D.host.d odd_one _
    (le_of_eq (selfDual B hcc hδ).symm) ?_).2.2
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨cmTheta 1 D.host.d • z, fun a => ?_, map_smul B.gC _ z⟩
  have := lamMM_smul (AR.om D) (hz a)
  rw [← theta_eq] at this
  exact this
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
