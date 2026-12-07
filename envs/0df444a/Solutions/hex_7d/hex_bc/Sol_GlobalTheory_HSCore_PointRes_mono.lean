-- Prove2me | solution 1 for GlobalTheory.HSCore.PointRes.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:15:32.22133+00:00
-- url     : https://prove2.me/submissions/708a9a83-9394-4a81-9207-758431667ac9

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeSmul
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory GlobalTheory.HSCore
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HSCore
namespace PointRes
theorem _root_.solution {X : Data F} {b b' J J' : ℝ} (h : PointRes X b J) (hb : b ≤ b') (hJ : J ≤ J') : PointRes X b' J' := by
  obtain ⟨m, θ, B, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨m, θ, B, h₁, h₂, h₃, fun i => (h₄ i).trans hb, fun E _ _ _ s hm hs x => ?_⟩
  obtain ⟨γ, g₁, g₂, g₃⟩ := h₅ E s hm hs x
  exact ⟨γ, g₁, g₂, by linarith⟩
end PointRes
end GlobalTheory.HSCore
