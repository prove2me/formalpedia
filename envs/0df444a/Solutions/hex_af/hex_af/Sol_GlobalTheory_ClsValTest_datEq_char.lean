-- Prove2me | solution 1 for GlobalTheory.ClsValTest.datEq_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:15:53.146892+00:00
-- url     : https://prove2.me/submissions/35c68cd2-8166-4b53-b1ec-bb4da49c19ea

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_StandardLatticeGoodPlace
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_NotLatsOKEven
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsValTest
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ClsValTest
theorem _root_.solution (d : DeltaDat Xo c n) {ψ ψ' : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ}
    {w : (Fin n → LevQ Dw d.l₂) → c.F} (h : DatEq d ψ w) (h' : DatEq d ψ' w) (hw : w ≠ 0)
    (s : Sim Dw) (hs : s.InGam l d.l₂) (kI : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) (σq : LevQ Dw d.l₂ ≃ LevQ Dw d.l₂)
    (h1 : ∀ a : Dw.La, (Submodule.Quotient.mk (s.f d.l₂.M a) : LaI Xo c d) = kI (Submodule.Quotient.mk a))
    (h2 : ∀ a : Dw.La, σq (Submodule.Quotient.mk a) = Submodule.Quotient.mk (s.f d.l₂.M a)) : ψ kI = ψ' kI := by
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hw
  have e := (h s hs kI σq h1 h2 q).symm.trans (h' s hs kI σq h1 h2 q)
  exact inv_injective (Units.ext (mul_right_cancel₀ hq e))
end GlobalTheory.ClsValTest
