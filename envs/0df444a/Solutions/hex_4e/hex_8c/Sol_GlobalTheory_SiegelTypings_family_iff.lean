-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.family_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:00:09.040652+00:00
-- url     : https://prove2.me/submissions/a216c5b2-8e9a-4bb1-a5a9-bf84471b120a

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_2b.hex_5a.Thm_GlobalTheory_SiegelTypings_principal_iff
import Theorems.hex_76.hex_ce.Thm_GlobalTheory_SiegelTypings_isLevel_lvOf
import Theorems.hex_d6.hex_0e.Thm_GlobalTheory_SiegelTypings_isSymmetricPair
import Theorems.hex_f8.hex_36.Thm_GlobalTheory_SiegelTypings_translFixed_of_ample
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_SiegelTypings_isSymplectic_of_translFixed
import Theorems.hex_e7.hex_a2.Thm_GlobalTheory_SiegelTypings_unram_iff
import Theorems.hex_07.hex_8f.Thm_GlobalTheory_SiegelTypings_points_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h M : ℕ} (p : ℕ) {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution {ζ : Bˣ} (hp : p ≠ 0) (hM : 2 ≤ M) (hζ : ζ ^ M = 1) (hu : IsUnit (M : B))
    (u : SiegPre h M (ζ : B) s) : FamilyObj p u ↔ FamilyTriple p ζ s u.A u.P (lvOf u) := by
  constructor
  · rintro ⟨a, b, c, d, e⟩
    have : Smooth s := SmoothOfRelativeDimension.smooth (h * (h + 1) / 2) s
    exact ⟨a, inferInstance, b, isSymmetricPair hM hu u, (principal_iff u).1 c, isLevel_lvOf u,
      isSymplectic_of_translFixed (by omega) hζ hu u (translFixed_of_ample u c.1),
      (points_iff p hp hM hζ hu u).1 d, (unram_iff u).1 e⟩
  · rintro ⟨a, -, b, -, c, -, -, d, e⟩
    exact ⟨a, b, (principal_iff u).2 c, (points_iff p hp hM hζ hu u).2 d, (unram_iff u).2 e⟩
end GlobalTheory.SiegelTypings
