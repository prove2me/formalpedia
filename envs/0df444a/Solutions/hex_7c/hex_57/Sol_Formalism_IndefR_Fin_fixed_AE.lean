-- Prove2me | solution 1 for Formalism.IndefR.Fin.fixed_AE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:11:24.865053+00:00
-- url     : https://prove2.me/submissions/c57ead00-9f37-47c4-ab2e-77127595f928

import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DecompositionAlmostEverywhere
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
import Theorems.hex_ae.hex_0d.Thm_Formalism_IndefR_Fin_star_sqrt
import Theorems.hex_5c.hex_33.Thm_Formalism_IndefR_Fin_decomp_AE
import Theorems.hex_24.hex_9d.Thm_Formalism_IndefR_Fin_two_mul_eq_zero
import Theorems.hex_6d.hex_83.Thm_Formalism_IndefR_Fin_cA_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_61.Thm_Formalism_IndefR_Fin_cA_incA
import Theorems.hex_ee.hex_2f.Thm_UpperTheory_Reformulated_B_DecompositionAlmostEverywhere_decomp_AE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin
theorem _root_.solution (hadj : Algebra.adjoin D.host.F {D.host.sqrtMinusD} = ⊤) {z : AE D} (hz : cA D z = z) :
    ∃ r : AF D.host.F, z = algebraMap (AF D.host.F) (AE D) r := by
  obtain ⟨p, q, rfl⟩ := decomp_AE hadj z
  refine ⟨p, ?_⟩
  have hcu : cA D (incA D D.host.sqrtMinusD) = -incA D D.host.sqrtMinusD := by rw [cA_incA, star_sqrt, map_neg]
  have hcp : ∀ x : AF D.host.F, cA D (algebraMap (AF D.host.F) (AE D) x) = algebraMap (AF D.host.F) (AE D) x :=
    cA_alg
  rw [map_add, map_mul, hcp, hcp, hcu] at hz
  have h0 : (2 : AE D) * (algebraMap (AF D.host.F) (AE D) q * incA D D.host.sqrtMinusD) = 0 := by
    linear_combination -hz
  rw [two_mul_eq_zero h0, add_zero]
end Formalism.IndefR.Fin
