-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitLin.continuous_circle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:08.243662+00:00
-- url     : https://prove2.me/submissions/a3edde6b-14de-4df8-9f83-5a3023518591

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhitLin
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Continuous ψ) :
    Continuous fun x : F => ((ψ (-x) : Circle) : ℂ) :=
  (by first | exact continuous_subtype_val | exact continuous_induced_dom | fun_prop : Continuous fun z : Circle => (z : ℂ)).comp (hψ.comp continuous_neg)
end GlobalTheory.CompanionTheory.WhitLin
