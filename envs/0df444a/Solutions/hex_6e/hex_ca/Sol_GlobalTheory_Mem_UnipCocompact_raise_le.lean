-- Prove2me | solution 1 for GlobalTheory.Mem.UnipCocompact.raise_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:51:57.921472+00:00
-- url     : https://prove2.me/submissions/9b290db9-3d5d-497b-9b3e-57ceffe536c2

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnipCocompact
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
omit [Fintype ι]
namespace GlobalTheory.Mem.UnipCocompact
theorem _root_.solution (i : ℕ) : raise ε w (i + 1) ≤ raise ε w i := fun _ hx a b hab => hx a b (by push_cast; omega)
end GlobalTheory.Mem.UnipCocompact
