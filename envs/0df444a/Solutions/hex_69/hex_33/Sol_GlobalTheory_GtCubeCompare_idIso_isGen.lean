-- Prove2me | solution 1 for GlobalTheory.GtCubeCompare.idIso_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:26.802858+00:00
-- url     : https://prove2.me/submissions/8764613e-817f-4d3e-97e6-0e0919c99962

import Mathlib
import Definitions.hex_34.hex_7d.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_CubicalPullbackLaw
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_47.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_CanonGenIsGen
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_12.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_res
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_19.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_gU_cocycle
import Theorems.hex_a6.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_gU_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gm gm_res gm_pull unit_ext exists_chart gm_cocycle gm_self)
open GlobalTheory GlobalTheory.GtCubeCompare
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.GtCubeCompare
theorem _root_.solution {L : LB X} (hL : L.IsLB) : (idIso L).IsGen := by
  rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  apply Pdiv.PullbackComparison.unit_ext
  intro x hx
  have h11 : x ∈ L.U p₁ := hx.1.1
  have h12 : x ∈ L.U p₂ := hx.1.2
  have h21 : x ∈ L.U q₁ := hx.2.1
  have h22 : x ∈ L.U q₂ := hx.2.2
  rw [map_mul, Pdiv.PullbackComparison.gU_res, Pdiv.PullbackComparison.gU_res]
  erw [Transport.gU_div L L (p₁, p₂) (q₁, q₂) x hx.1 hx.2]
  have c1 := Transport.gU_cocycle hL x h11 h21 h22
  have c2 := Transport.gU_cocycle hL x h11 h12 h22
  show Pdiv.PullbackComparison.gU x (⟨h11, h12⟩ : x ∈ L.U p₁ ⊓ L.U p₂) (L.g p₁ p₂) =
    Pdiv.PullbackComparison.gU x (⟨h11, h21⟩ : x ∈ L.U p₁ ⊓ L.U q₁) (L.g p₁ q₁) *
      (Pdiv.PullbackComparison.gU x (⟨h12, h22⟩ : x ∈ L.U p₂ ⊓ L.U q₂) (L.g p₂ q₂))⁻¹ *
      Pdiv.PullbackComparison.gU x (⟨h21, h22⟩ : x ∈ L.U q₁ ⊓ L.U q₂) (L.g q₁ q₂)
  rw [eq_mul_inv_of_mul_eq c2, ← c1, mul_right_comm]
end GlobalTheory.GtCubeCompare
