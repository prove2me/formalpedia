-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalTestVectors.isOpen_tSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:14.655984+00:00
-- url     : https://prove2.me/submissions/426efee0-649d-4cd3-9b38-0e273da41dc1

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Theorems.hex_37.hex_32.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_continuous_iwPt
import Theorems.hex_92.hex_71.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_isOpen_nS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalTestVectors
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LocalTestVectors
theorem _root_.solution {S : Set (GL (Fin 2) F)} (hS : IsOpen S) : IsOpen (tSet S) :=
  ((GLnLocal.isOpen_integralGL F 2).preimage (continuous_snd.comp continuous_snd)).inter
    ((isOpen_nS hS).preimage continuous_iwPt)
end GlobalTheory.CompanionTheory.LocalTestVectors
