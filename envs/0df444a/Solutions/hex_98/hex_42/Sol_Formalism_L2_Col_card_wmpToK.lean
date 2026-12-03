-- Prove2me | solution 1 for Formalism.L2.Col.card_wmpToK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:31:00.664162+00:00
-- url     : https://prove2.me/submissions/1775f668-643d-4c14-a1fc-c7ccd576c5c0

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module (𝓞 E) V] [Module (𝓞 E ⧸ P.asIdeal) V]
    [IsScalarTower (𝓞 E) (𝓞 E ⧸ P.asIdeal) V]
namespace Formalism.L2.Col
theorem _root_.solution (p : Submodule (𝓞 E) V) : Nat.card (wmpToK P p) = Nat.card p :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
end Formalism.L2.Col
