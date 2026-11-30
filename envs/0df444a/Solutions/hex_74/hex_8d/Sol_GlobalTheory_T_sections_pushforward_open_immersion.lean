-- Prove2me | solution 1 for GlobalTheory.T.sections_pushforward_open_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:25.898701+00:00
-- url     : https://prove2.me/submissions/d9bdacd3-8d5f-4a19-ab61-f7a8dc5ae897

import Mathlib
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPushforwardOpenImmersion
import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPushforwardOpenImmersionStatement
import Theorems.hex_e6.hex_95.Thm_GlobalTheory_SecTransport_exists_secOn_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}} (t : SAB H S) (t' : SAB H S') (v : S' ⟶ S) [IsOpenImmersion v] (n : SABMap t' t v) (U' : S'.Opens) (θ' : ∀ i, Γ(t'.G.left, t'.G.hom ⁻¹ᵁ U' ⊓ t'.PP.L.U i)), θ' ∈ secOn t'.PP.L (t'.G.hom ⁻¹ᵁ U') → ∃ θ : ∀ i, Γ(t.G.left, t.G.hom ⁻¹ᵁ (v ''ᵁ U') ⊓ t.PP.L.U i), θ ∈ secOn t.PP.L (t.G.hom ⁻¹ᵁ (v ''ᵁ U')) ∧ ∀ (g : t'.G.left) (j : t'.PP.L.ι), g ∈ t'.G.left.basicOpen (θ' j) → ∃ i, n.φ.base g ∈ t.G.left.basicOpen (θ i) := by
  first | exact @GlobalTheory.SecTransport.exists_secOn_image | exact GlobalTheory.SecTransport.exists_secOn_image | (intros; apply GlobalTheory.SecTransport.exists_secOn_image <;> assumption)
end _root_.GlobalTheory.T
