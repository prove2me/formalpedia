-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeBridge.GaussSum.hval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:22.146048+00:00
-- url     : https://prove2.me/submissions/6a4b58c5-4b84-4cf7-bdfc-2ed2b4b81638

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_b7.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeGaussSumLocalTerm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBridge GlobalTheory.CompanionTheory.HeckeBridge.GaussSum
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.HeckeBridge.GaussSum
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) (x : E) :
    Valued.v (algebraMap E (v.adicCompletion E) x) = v.valuation E x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
end GlobalTheory.CompanionTheory.HeckeBridge.GaussSum
