-- Prove2me | solution 1 for UpperTheory.V.KT.Sx.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:34:28.356816+00:00
-- url     : https://prove2.me/submissions/5ef59a86-a275-4bdd-99ae-d5dc7b46730b

import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono
import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}
namespace UpperTheory.V.KT
namespace Sx
theorem _root_.solution {p : ℕ} (g : Gm L N) (t : Sx L N p) (j : Fin (p + 1)) :
    (g • t).1 j = g • t.1 j := rfl
end Sx
end UpperTheory.V.KT
