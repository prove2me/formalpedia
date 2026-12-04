-- Prove2me | solution 1 for GlobalTheory.Vanishing.comap_map_stalkMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:03.089483+00:00
-- url     : https://prove2.me/submissions/843c79e0-3ccc-4b80-b38f-c8c03df1317f

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {B : LB Y} {B' : LB Y'} {O : Y.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {n : ℕ}
  (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
namespace GlobalTheory.Vanishing
theorem _root_.solution [Flat φ] (z : Y') (J : Ideal (Y.presheaf.stalk (φ z))) :
    (J.map (φ.stalkMap z).hom).comap (φ.stalkMap z).hom = J := by
  let _ := (φ.stalkMap z).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (φ z)) (Y'.presheaf.stalk z) := Flat.stalkMap φ z
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (φ z)) (Y'.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap z).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (φ z)) (Y'.presheaf.stalk z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat J
end GlobalTheory.Vanishing
