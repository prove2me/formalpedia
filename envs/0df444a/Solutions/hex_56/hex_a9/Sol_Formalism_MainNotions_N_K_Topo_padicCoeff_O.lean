-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.padicCoeff_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:49:15.321501+00:00
-- url     : https://prove2.me/submissions/5cc2c26f-060c-4a38-a15e-2c96b4fcdae6

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_31.hex_27.Thm_Formalism_MainNotions_N_K_Topo_l_mem_max
import Theorems.hex_d2.hex_ec.Thm_Formalism_MainNotions_N_K_Topo_l_ne_zero
import Theorems.hex_e9.hex_a2.Thm_Formalism_MainNotions_N_K_Topo_compact_O
import Theorems.hex_96.hex_46.Thm_Formalism_MainNotions_N_K_Topo_t2Space_nd_O
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_ne_zero
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
open Formalism.RepresentationBoundsCohomology.FIN (IsCycG)
variable {D : D7} (i : D.nd.Loc)
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution : PadicCoeff (D.nd.l i) (D.nd.O i) where
  ring := D.nd.trO i
  compact := compact_O i
  t2 := t2Space_nd_O i
  adic := D.nd.O_adic i
  p_mem := l_mem_max i
  p_ne := l_ne_zero i
end Formalism.MainNotions.N.K.Topo
