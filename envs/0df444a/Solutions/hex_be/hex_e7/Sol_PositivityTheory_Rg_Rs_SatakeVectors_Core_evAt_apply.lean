-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SatakeVectors.Core.evAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:05.117719+00:00
-- url     : https://prove2.me/submissions/76fac9b3-e46c-4b34-8a48-80b2ec57ea66

import Definitions.hex_8d.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreB
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
import Definitions.hex_02.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SatakeVectors PositivityTheory.Rg.Rs.SatakeVectors.Core
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.SatakeVectors.Core
theorem _root_.solution {m : ℕ} (U : Submodule ℂ (Sm E m)) (x : GA E m) (ψ : U) : evAt U x ψ = ψ.1.1 x := rfl
end PositivityTheory.Rg.Rs.SatakeVectors.Core
