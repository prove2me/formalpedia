-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinQ.natCast_mem_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:23.065387+00:00
-- url     : https://prove2.me/submissions/ee451514-47fb-499a-a1c9-3b59e68a2855

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Theorems.hex_39.hex_74.Thm_GlobalTheory_CompanionTheory_HalfIntegral_pOf_eq_prime
import Theorems.hex_41.hex_a2.Thm_GroundTheory_Global_DirichletHecke_asIdeal_eq_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinQ
namespace GlobalTheory.CompanionTheory.RankinQ
theorem _root_.solution (v : Pl) (n : ℕ) : (n : 𝓞 ℚ) ∈ v.asIdeal ↔ pOf v ∣ n := by
  rw [DirichletHecke.asIdeal_eq_span, Ideal.mem_span_singleton, GlobalTheory.CompanionTheory.HalfIntegral.pOf_eq_prime,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast, map_natCast, Int.natCast_dvd_natCast]
end GlobalTheory.CompanionTheory.RankinQ
