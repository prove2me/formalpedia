-- Prove2me | solution 1 for GlobalTheory.T.polarization_glue_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:16.275791+00:00
-- url     : https://prove2.me/submissions/e5f80333-9517-449c-9357-d286727d2e51

import Mathlib
import Definitions.hex_3d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCover
import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_55.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCoverStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_3e.hex_0f.Thm_GlobalTheory_TorRef_isPhiDiv_of_openCover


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
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {ω : ∀ i, R i →+* c.F} (Z : Model Xo c β) (C : ∀ i, Model Xo c (ω i)) (u : ∀ i, (C i).X ⟶ Z.X) (φ : InvFun (𝓞 E)) (DZ : EffCartierData Z.X) (BD : ∀ i, EffCartierData (C i).X), (∀ i, IsOpenImmersion (u i)) → (∀ i, (C i).j ≫ u i = Z.j) → (∀ i, Nonempty (SABMap (C i).t Z.t (u i))) → (∀ x : Z.X, ∃ i, x ∈ Set.range (u i)) → (∀ i, DZ.idealSheaf.comap (u i) = (BD i).idealSheaf) → (∀ i, IsPhiDiv φ (C i) (BD i)) → IsPhiDiv φ Z DZ := by
  first | exact @GlobalTheory.TorRef.isPhiDiv_of_openCover | exact GlobalTheory.TorRef.isPhiDiv_of_openCover | (intros; apply GlobalTheory.TorRef.isPhiDiv_of_openCover <;> assumption)
end _root_.GlobalTheory.T
