-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.ev_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:48:50.452281+00:00
-- url     : https://prove2.me/submissions/1fb6754f-d0be-433a-a9d4-cabd9b687d6c

import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
import Definitions.hex_43.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SandMemCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace UpperTheory.V.Lit.Dr
theorem _root_.solution {d : ℕ} (φ : Sm E a) (v : Fin d → ℂ) (g : GA E a) : ev (φ ⊗ₜ[ℂ] v) g = φ.1 g • v := rfl
end UpperTheory.V.Lit.Dr
