-- Prove2me | solution 1 for GlobalTheory.Relabel.TwIso.rel_iff_isoG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:10:19.027326+00:00
-- url     : https://prove2.me/submissions/56e3820a-5543-420a-a758-b924452b7897

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Theorems.hex_6a.hex_f0.Thm_GlobalTheory_Ex_NumD_Hom_ofIso_rel
import Theorems.hex_8b.hex_af.Thm_GlobalTheory_Ex_NumD_Hom_rel_iff
import Theorems.hex_8a.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.Relabel GlobalTheory.Relabel.TwIso
variable {O : Type} [CommRing O] {N N' : NumD O} {k : ℕ} (β : N.Form k) (u : Oˣ)
namespace GlobalTheory.Relabel.TwIso
theorem _root_.solution {M M' : NumD O} (J : NumD.Iso M M') (g : M.Gt) (g' : M'.Gt) : J.Rel g g' ↔ g' = isoG J g := by
  rw [← NumD.Hom.ofIso_rel, NumD.Hom.rel_iff]
  exact Iff.rfl
end GlobalTheory.Relabel.TwIso
