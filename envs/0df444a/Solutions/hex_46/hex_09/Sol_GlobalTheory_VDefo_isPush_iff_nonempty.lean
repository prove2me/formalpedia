-- Prove2me | solution 1 for GlobalTheory.VDefo.isPush_iff_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:12.369283+00:00
-- url     : https://prove2.me/submissions/de0d9f37-41d7-4c04-881f-266ccc3d75e2

import Mathlib
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LubinTateDeformation
import Definitions.hex_73.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TruncQuotSymmTruncTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.VDefo
open GlobalTheory.VDiv GlobalTheory.PDiv
variable (p : ℕ) [Fact p.Prime] {O Or : Type} [CommRing O] [CommRing Or] [IsLocalRing Or]
  [Algebra O Or] (Hb : VarpiDivModule p O (ResidueField Or))
variable {p Hb}
namespace GlobalTheory.VDefo
theorem _root_.solution {S S' : Type} [CommRing S] [Algebra O S] [CommRing S'] [Algebra O S']
    {red : S →+* ResidueField Or} {red' : S' →+* ResidueField Or} {f : S →+* S'}
    {D : Defo p Hb S red} {D' : Defo p Hb S' red'} : IsPush f D D' ↔ Nonempty (Push f D D') :=
  ⟨fun ⟨t, h1, h2, h3⟩ => ⟨⟨t, h1, h2, h3⟩⟩, fun ⟨P⟩ => P.isPush⟩
end GlobalTheory.VDefo
