-- Prove2me | solution 1 for GlobalTheory.T.polarization_cover_twisted_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:36.469574+00:00
-- url     : https://prove2.me/submissions/16ed81d9-581a-4521-a33a-c5fc66bb7824

import Mathlib
import Definitions.hex_4e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationCoverTwistedInvariant
import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationCoverTwistedInvariantStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_a5.Thm_GlobalTheory_PolGlue_exists_charts_of_pol
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PolMapSt → ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {I : Type} [Finite I] {R : I → Type} [∀ i, CommRing (R i)] {a : I → 𝓞 c.F} {b : ∀ i, 𝓞 c.F →+* R i} {ω : ∀ i, R i →+* c.F} (C : ∀ i, Model Xo c (ω i)) (φ : InvFun (𝓞 E)) (m : ℕ) (BD : ∀ i, EffCartierData (C i).X), IsTwInv H φ → IsCover (algebraMap (𝓞 c.F) c.F) R a b ω → (∀ i, IsPol φ m (C i) (BD i)) → ∃ (Z : GMod Xo c) (u : ∀ i, (C i).X ⟶ Z.X), ∀ i, IsChartOf Z (C i) (a i) (b i) (u i) := by
  first | exact @GlobalTheory.PolGlue.exists_charts_of_pol | exact GlobalTheory.PolGlue.exists_charts_of_pol | (intros; apply GlobalTheory.PolGlue.exists_charts_of_pol <;> assumption)
end _root_.GlobalTheory.T
