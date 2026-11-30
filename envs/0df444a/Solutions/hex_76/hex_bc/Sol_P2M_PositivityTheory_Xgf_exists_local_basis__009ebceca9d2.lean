-- Prove2me | solution 1 for P2M_PositivityTheory_Xgf_exists_local_basis__009ebceca9d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:21.274333+00:00
-- url     : https://prove2.me/submissions/8528f46d-a847-4594-a05c-3543b5690ee4

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Definitions.hex_2f.hex_c8.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DLocBasis
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_28.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff
import Theorems.hex_74.hex_74.Thm_PositivityTheory_Xgf_exists_local_basis_cm_order
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (M : Type) [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M] [Module.IsTorsionFree (𝓞 E) M] (I : Type) [Fintype I] (ℓ : ℕ), ℓ.Prime → Fintype.card I = Module.finrank (𝓞 E) M → ∃ x : I → M, IsLocBasis (𝓞 E) ℓ x := by
  intro E _ _ M _ _ _ _ I _ ℓ hℓ hcard
  obtain ⟨b, hb⟩ := GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.locBasis' (𝓞 E) ℓ hℓ (M := M)
  let e : I ≃ Fin (Module.finrank (𝓞 E) M) := Fintype.equivFinOfCardEq hcard
  refine ⟨b ∘ e, hb.1.comp e e.injective, ?_⟩
  obtain ⟨n, hn, hsp⟩ := hb.2
  refine ⟨n, hn, fun y => ?_⟩
  have : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
  rw [this]
  exact hsp y
end PositivityTheory.Xgf
