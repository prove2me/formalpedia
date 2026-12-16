-- Prove2me | solution 1 for GlobalTheory.T.toy_entPl_canOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:57.396666+00:00
-- url     : https://prove2.me/submissions/79695acd-eada-44d6-8d50-dc6473cdf11f

import Mathlib
import Definitions.hex_0a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinors
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_a4.hex_97.Thm_GlobalTheory_Mem_CanonicalSurjection_canOnto_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Pl : Examples₂.EntPl D), CanOnto Pl := by
  first | exact @GlobalTheory.Mem.CanonicalSurjection.canOnto_all | exact GlobalTheory.Mem.CanonicalSurjection.canOnto_all | (intros; apply GlobalTheory.Mem.CanonicalSurjection.canOnto_all <;> assumption)
end _root_.GlobalTheory.T
