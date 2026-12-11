-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.Base.eNat_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T04:59:17.548545+00:00
-- url     : https://prove2.me/submissions/649e0de0-2256-4536-b628-fc6844d77fe8

import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_94.hex_45.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ThIndep
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Theorems.hex_54.hex_3f.Thm_Formalism_L2_Ker_Cd_mem_ThSp_of
import Theorems.hex_c0.hex_42.Thm_Formalism_L2_Ker_Cd_Base_isAdmissible_flagPair_of_unitriangular_left_automorphism
import Theorems.hex_34.hex_ab.Thm_Formalism_L2_Ker_Cd_Base_first_coordinate_admissible
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Ker_Cd_Base_thZeroMem
import Theorems.hex_c2.hex_7e.Thm_Formalism_L2_Ker_Cd_Base_thHalf_mem
import Theorems.hex_d8.hex_24.Thm_Formalism_L2_Ker_Cd_Base_latAll
import Theorems.hex_8b.hex_45.Thm_Formalism_L2_Ker_Cd_Base_chiFac_norm
import Theorems.hex_ce.hex_ff.Thm_Formalism_L2_Ker_Cd_Inhab_mem_stdL
import Theorems.hex_e9.hex_b7.Thm_Formalism_L2_Ker_Cd_Inhab_single_mem_stdL
import Theorems.hex_4c.hex_ad.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_normSq_const_mul
import Theorems.hex_5b.hex_27.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_operator_isometry
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_04.hex_58.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_single_mem_stdL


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.L2.Th1.H
open Formalism.MainNotions
open Formalism.L2.Ker.Cd.Inhab (mem_stdL single_mem_stdL)
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
open Formalism.L2.Ker.Cd.Base
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.Cd.Base
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (h0 : δ ≠ 0) (hS : B.StdOK)
    (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (hA : TaylorLogMetric.admitted D N N' L L') :
    TaylorLogMetric.normSq D B.tor (TaylorLogMetric.La D B.tor L L') (B.eNat χ N N' L L')
      = TaylorLogMetric.normSq D B.tor (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N')) (B.thZero N N') := by
  have hL := B.latAll hcc hδ h0
  have hI := theta_operator_isometry D cc hcc δ hδ
  have e : B.eNat χ N N' L L' = fun z => chiFac χ N N' L L' * B.thMoved N N' L L' z := rfl
  rw [e, normSq_const_mul, chiFac_norm χ hχ hA, one_pow, one_mul]
  have m0 : B.thZero N N' ∈ TaylorLogMetric.Th D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N') :=
    mem_ThSp_of D B.tor _ _ (B.thZeroMem hS N N')
  have m1 : B.thHalf N N' L ∈ TaylorLogMetric.Th D B.tor L (StandardLatticesGL3.stdL D N') :=
    mem_ThSp_of D B.tor _ _ (B.thHalf_mem hS hL hA)
  have s2 := hI N N' _ _ _ _ (isAdmissible_flagPair_of_unitriangular_left_automorphism hA) hA _ m1
  have s1 := hI N N' _ _ _ _ (first_coordinate_admissible hA) (isAdmissible_flagPair_of_unitriangular_left_automorphism hA) _ m0
  exact s2.trans s1
end Formalism.L2.Ker.Cd.Base
