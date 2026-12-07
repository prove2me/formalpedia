-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel.mem_Gamma0Level_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:39.600604+00:00
-- url     : https://prove2.me/submissions/05419424-1227-4de1-a101-a1612509ed99

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacter
import Theorems.hex_d7.hex_9e.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff_forall
import Theorems.hex_2b.hex_03.Thm_GroundTheory_Automorphic_GL2Classical_coe_levelUnit
import Theorems.hex_ea.hex_75.Thm_GroundTheory_Automorphic_GL2Classical_mem_levelIdeal_iff
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
namespace GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
theorem _root_.solution (N : ℕ) [NeZero N] (u : AdelicGLn.FiniteAdelicGL ℚ 2)
    (hint : ∀ v : Pl, glAt v u ∈ integralGL (Qv v) 2)
    (hlev : ∀ v : Pl, ((N : Qv v))⁻¹ * glAt v u 1 0 ∈ 𝒪[Qv v]) : u ∈ Gamma0Level N := by
  refine ⟨(AdelicGLn.mem_integralFiniteGL_iff_forall ℚ 2).2 fun v => ?_, ?_⟩
  · have e : (AdelicGLn.finiteRestrictedEquiv ℚ 2 u v : GL (Fin 2) (Qv v)) = glAt v u :=
      Units.ext (Matrix.ext fun a b => rfl)
    rw [e]
    exact hint v
  · rw [GL2Classical.mem_levelIdeal_iff, mem_integralFiniteAdeles]
    intro v
    have hw : adeleAt v ((((GL2Classical.levelUnit N)⁻¹ : Afˣ)) : Af) = ((N : Qv v))⁻¹ := by
      have h1 : ((((GL2Classical.levelUnit N)⁻¹ : Afˣ)) : Af) * (N : Af) = 1 := by
        rw [← GL2Classical.coe_levelUnit N, Units.inv_mul]
      have h2 := congrArg (adeleAt v) h1
      rw [map_mul, map_natCast, map_one] at h2
      exact eq_inv_of_mul_eq_one_left h2
    have e : (((((GL2Classical.levelUnit N)⁻¹ : Afˣ)) : Af) *
        (u : Matrix (Fin 2) (Fin 2) Af) 1 0) v = ((N : Qv v))⁻¹ * glAt v u 1 0 := by
      rw [← hw]
      exact map_mul (adeleAt v) _ _
    rw [e]
    exact (mem_valuationInteger_iff v _).1 (hlev v)
end GlobalTheory.CompanionTheory.RankinSelberg.LiftLevel
