-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.sand_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:49:05.562198+00:00
-- url     : https://prove2.me/submissions/a655d61b-527f-4545-9a64-12f16c1f9eca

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
namespace UpperTheory.V.Lit.Dr
theorem _root_.solution (g : GL (Fin a) (Cinf E)) (p : HV E a) :
    Matrix.of (sand g p).1 = g.val * Matrix.of p.1 * star g.val := rfl
end UpperTheory.V.Lit.Dr
