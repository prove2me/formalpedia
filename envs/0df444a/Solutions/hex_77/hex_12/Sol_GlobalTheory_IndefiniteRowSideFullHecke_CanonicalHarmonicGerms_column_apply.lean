-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms.column_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:28:48.082826+00:00
-- url     : https://prove2.me/submissions/f107f24a-efcb-44e9-aa97-aafe3a958d4b

import Mathlib
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_55.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_CanonicalHarmonicGerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms
theorem _root_.solution {n : ℕ} (m : LtN Dw n →₀ ℕ) (b : Fin n) (ℓ : Lt1 Dw) :
    column m b ℓ = m ⟨ℓ.1, ℓ.2, b⟩ := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms
