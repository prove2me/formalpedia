-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation.IsModulus.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:50.519261+00:00
-- url     : https://prove2.me/submissions/6d55d06e-cb87-4f90-8517-992d45eb5350

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_ClassSums_ReadingWithSpecialisation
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation
namespace IsModulus
theorem _root_.solution {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {w : E}
    {v : TF n g} {ρ ρ' : ℝ} (h : IsModulus X bas idx w v ρ) (h' : IsModulus X bas idx w v ρ')
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) (hu : IsUnitFr X x) {θ : (Fin g → ℂ) → ℂ}
    (h1 : IsTheta1 X bas idx w x X.Λ θ) (h2 : MeanOne X bas idx x X.Λ θ) {z : Fin n → Fin g → ℂ}
    (hz : thA X bas idx v x z ≠ 0) : ρ = ρ' :=
  mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) ((h x hx hu θ h1 h2 z).symm.trans (h' x hx hu θ h1 h2 z))
end IsModulus
end GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation
