-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.mp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:16.390061+00:00
-- url     : https://prove2.me/submissions/2565f205-39b1-44b0-b097-b1e694d7fe5b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Theorems.hex_b5.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_modulus_pos__82d7798395a5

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
theorem _root_.solution (a : Fˣ) (s t : ℂ) : mp a (s + t) = mp a s * mp a t :=
  Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (modulus_pos' a).ne')
end GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
