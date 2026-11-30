-- Prove2me | solution 1 for GlobalTheory.OneBasis.TraitDescent.gs_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:23:15.01712+00:00
-- url     : https://prove2.me/submissions/3028d00e-2981-4d29-b093-d007f10813af

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {S F : Type} [CommRing S] [CommRing F] {fS : S →+* F} {X Y Y' : Scheme.{0}}
  {π : Y ⟶ Spec (CommRingCat.of S)} {π' : Y' ⟶ Spec (CommRingCat.of F)} {p : Y' ⟶ Y}
  (H : IsPullback p π' π (Spec.map (CommRingCat.ofHom fS))) {n : ℕ} (c : Fin n → F)
namespace GlobalTheory.OneBasis.TraitDescent
theorem _root_.solution {U : Y.Opens} (a : Fin n → FnOver π U) (y : Y') (hy : p y ∈ U) :
    gs (𝟙 Y') y (p ⁻¹ᵁ U) (∑ i, c i • pullFn H.w (le_refl (p ⁻¹ᵁ U)) (a i) : FnOver π' _) =
      ∑ i, constVal π' y (c i) * gs p y U (a i) := by
  refine ((gs_eq (𝟙 Y') y (p ⁻¹ᵁ U) hy _).trans (by erw [map_sum, map_sum])).trans (Finset.sum_congr rfl fun i _ =>
    (gs_eq (𝟙 Y') y (p ⁻¹ᵁ U) hy _).symm.trans ((gs_smul π' (𝟙 Y') y (p ⁻¹ᵁ U) hy _ _).trans ?_))
  rw [gs_pullFn H.w _ _ _ y hy, Category.id_comp, Category.id_comp]
end GlobalTheory.OneBasis.TraitDescent
