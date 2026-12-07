-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.continuous_diagGL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:37.705524+00:00
-- url     : https://prove2.me/submissions/c27360d7-7188-4948-9200-2f25c228ec2a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
theorem _root_.solution (κ : GL (Fin 2) F) :
    Continuous fun a : Fˣ => (dg2 a 1 * κ : GL (Fin 2) F) := by
  have h : Continuous fun a : Fˣ => (dg2 a 1 : GL (Fin 2) F) := by
    rw [Units.continuous_iff]
    have hinv : Continuous fun a : Fˣ => ((a⁻¹ : Fˣ) : F) := Units.continuous_val.comp continuous_inv
    constructor
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact Units.continuous_val
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact hinv
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
  exact h.mul continuous_const
end GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
