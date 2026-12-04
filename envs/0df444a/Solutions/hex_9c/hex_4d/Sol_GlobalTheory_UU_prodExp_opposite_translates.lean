-- Prove2me | solution 1 for GlobalTheory.UU.prodExp_opposite_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:36.726616+00:00
-- url     : https://prove2.me/submissions/057e4751-4f35-4348-976e-a1ec6b7bdc1c

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubNDescentTelescope
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLimitUnit
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionTranslateTorus
import Definitions.hex_7b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProdExpOppositeTranslates
import Theorems.hex_a5.hex_5a.Thm_GlobalTheory_UU_ProdTransl_prodExp_of_normAt
import Theorems.hex_7b.hex_87.Thm_GlobalTheory_NormGen_exists_normAt
import Theorems.hex_2e.hex_b6.Thm_GlobalTheory_UU_torPt_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
namespace GlobalTheory.UU
theorem _root_.solution : GlobalFnsSt → AllPre fun {V} _ _ _ {D} {_} {G} _ _ U => ∀ (W : Type) [CommRing W] [IsLocalRing W] [Algebra V W], FinExt V W → ∀ (a : Multiplicative D.X →* Wˣ) (x : TA V W ⟶ G), U.TorPt a x → ∀ (k : ℕ) (σ : U.SecGT (TA V W) k) (ϑ : U.SecGT (TA V W) 1) (f) (g), U.ExpT (TA V W) k σ f → U.ExpT (TA V W) 1 ϑ g → ∃ σ'' : U.SecGT (TA V W) (k + 1), U.ProdExp (TA V W) (twist a f) (twist (a ^ k)⁻¹ g) σ'' := by
  intro hG V _ _ _ hV D A G _ _ U W _ _ _ hW a x hx k σ ϑ f g hf hg
  have hm := (GlobalTheory.UU.torPt_group hG V _ D A G U W).2
  have hx' : U.TorPt (a ^ k)⁻¹ (x ^ k)⁻¹ := (hm _ a _ x ((hm a a x x hx).2.2 k)).2.1
  obtain ⟨ν, hν⟩ := GlobalTheory.NormGen.exists_normAt V hV D A G U W hW a x hx
  obtain ⟨ν', hν'⟩ := GlobalTheory.NormGen.exists_normAt V hV D A G U W hW _ _ hx'
  exact ProdTransl.prodExp_of_normAt hG U a _ x k hx hx' ν hν ν' hν' σ ϑ f g hf hg
end GlobalTheory.UU
