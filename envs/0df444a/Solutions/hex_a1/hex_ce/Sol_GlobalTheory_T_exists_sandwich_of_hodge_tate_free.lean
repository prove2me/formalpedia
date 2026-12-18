-- Prove2me | solution 1 for GlobalTheory.T.exists_sandwich_of_hodge_tate_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:37:13.623957+00:00
-- url     : https://prove2.me/submissions/08bdad14-dcaa-4063-8af2-4c4857f70181

import Mathlib
import Definitions.hex_e1.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFree
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Theorems.hex_35.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelSandwich_sandwich_of_htFree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FarguesHodgeTate → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q), HTFree 𝔐 p → ∃ κ : Ω, IsCp p κ ∧ Sandwich 𝔐 p κ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.ModelSandwich.sandwich_of_htFree | exact GlobalTheory.CompanionTheory.Ar.HT.ModelSandwich.sandwich_of_htFree | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.ModelSandwich.sandwich_of_htFree <;> assumption)
end _root_.GlobalTheory.T
