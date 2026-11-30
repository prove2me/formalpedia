-- Prove2me | solution 1 for GlobalTheory.ThetaLocal.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:08:22.701487+00:00
-- url     : https://prove2.me/submissions/1978dfbc-ff7c-4926-8837-da91e2dbd464

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_NormGlue_mem_of_range
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open GlobalTheory.ThetaLocal
open NormGlue
namespace GlobalTheory.ThetaLocal
theorem _root_.solution {X G : Scheme.{0}} (p₁ p₂ : X ⟶ G) {E E' : G.Opens} (t : Γ(G, E)ˣ) (t' : Γ(G, E')ˣ)
    (V : X.Opens) (h₁ : V ≤ p₁ ⁻¹ᵁ E) (h₂ : V ≤ p₂ ⁻¹ᵁ E') :
    ∃ u : Γ(X, V)ˣ, (∀ (Y : Scheme.{0}) (r : Y ⟶ X) (y : Y), r y ∈ V →
      gm r y V u = gm (r ≫ p₁) y E t * (gm (r ≫ p₂) y E' t')⁻¹) ∧
      ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ X), Set.range x ⊆ V →
        ‖valF x V u.val‖ * ‖valF (x ≫ p₂) E' t'.val‖ = ‖valF (x ≫ p₁) E t.val‖ := by
  have k : ∀ (Y : Scheme.{0}) (r : Y ⟶ X) (y : Y), r y ∈ V →
      gm r y V (Semi.res h₁ (pullU p₁ E t) * (Semi.res h₂ (pullU p₂ E' t'))⁻¹) =
        gm (r ≫ p₁) y E t * (gm (r ≫ p₂) y E' t')⁻¹ := fun Y r y hy => by
    rw [map_mul, map_inv, gm_res r y h₁ hy, gm_res r y h₂ hy, gm_pull r p₁ y _ (h₁ hy), gm_pull r p₂ y _ (h₂ hy)]
  refine ⟨_, k, fun p _ x hx => ?_⟩
  let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint _
  have hz := mem_of_range hx z
  rw [← norm_mul]
  congr 1
  apply (toStk z).injective
  rw [map_mul, toStk_valF x _ z hz, toStk_valF (x ≫ p₁) _ z (h₁ hz), toStk_valF (x ≫ p₂) _ z (h₂ hz), k _ x z hz,
    ← Units.val_mul, inv_mul_cancel_right]
end GlobalTheory.ThetaLocal
