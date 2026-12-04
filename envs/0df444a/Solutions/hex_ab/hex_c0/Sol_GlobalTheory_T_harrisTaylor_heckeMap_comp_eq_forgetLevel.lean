-- Prove2me | solution 1 for GlobalTheory.T.harrisTaylor_heckeMap_comp_eq_forgetLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:33:51.652607+00:00
-- url     : https://prove2.me/submissions/01af4aca-080e-42bb-bf26-d87e819d510c

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevel
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_0f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevelStatement
import Theorems.hex_23.hex_7b.Thm_GlobalTheory_UPel_HT_Hecke_heckeMap_comp_forget


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (g g' : D.La →ₗ[D.O] D.La) (c c' k N : ℕ), k.Coprime p → 3 ≤ N → N.Coprime p → (∀ x, g (g' x) = k • x) → (∀ x, g' (g x) = k • x) → c * c' = k ^ 2 → ∀ (hc : (N * k * k).Coprime p) (F : RepFam b N) (F₁ : RepFam b (N * k)) (F₂ : RepFam b (N * k * k)) (π : F₁.X ⟶ F.X) (π₁ : F₂.X ⟶ F₁.X), IsHeckeMap g c k N F F₁ π → IsHeckeMap g' c' k (N * k) F₁ F₂ π₁ → Nonempty (ObjMap (F₂.univ.forget N ⟨k * k, by ring⟩ hc) F.univ (π₁ ≫ π)) := by
  first | (exact @GlobalTheory.UPel.HT.Hecke.heckeMap_comp_forget) | (exact GlobalTheory.UPel.HT.Hecke.heckeMap_comp_forget) | (intros; apply GlobalTheory.UPel.HT.Hecke.heckeMap_comp_forget <;> assumption)
end _root_.GlobalTheory.T
