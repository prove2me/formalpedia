-- Prove2me | solution 1 for GlobalTheory.ZM.SegreCoord.col_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:05:59.501687+00:00
-- url     : https://prove2.me/submissions/6db0b8a4-1582-4f61-af2e-f83e23a045c9

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_ba.hex_8c.Thm_GlobalTheory_ZM_SegreCoord_split_near
import Theorems.hex_81.hex_42.Thm_GlobalTheory_T_isSectionCoordinateVector_of_locally_on_ring
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale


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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SegreCoord
open GlobalTheory.ZM.RepBC GlobalTheory.AbLaw.Segre
variable {X Y P : Scheme.{0}} (p : P ⟶ X) (q : P ⟶ Y) {H : LB X} {K : LB Y} {σ₁ σ₂ : Type}
  (s : σ₁ → H.Sec) (t : σ₂ → K.Sec)
namespace GlobalTheory.ZM.SegreCoord
theorem _root_.solution (hH : H.IsLB) (hK : K.IsLB) {T : Type} [CommRing T] (x : Sp T ⟶ P)
    (w : σ₁ × σ₂ → T) (hw : SecCoord (box p q H K) (fun i : σ₁ × σ₂ => boxSec p q (s i.1) (t i.2)) x w)
    (k : σ₁ × σ₂) (hk : IsUnit (w k)) :
    SecCoord H s (x ≫ p) (fun i => w (i, k.2)) ∧ SecCoord K t (x ≫ q) (fun j => w (k.1, j)) := by
  constructor
  · refine GlobalTheory.T.isSectionCoordinateVector_of_locally_on_ring X H σ₁ s T _ _ hH (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k.1, rfl⟩) hk) fun z => ?_
    obtain ⟨T', _, φ, h1, h2, a, b, ha, hb, e⟩ := split_near p q s t hH hK x w hw z
    refine ⟨T', _, φ, h1, h2, ?_⟩
    have hu : IsUnit (b k.2) := isUnit_of_mul_isUnit_right (e k ▸ hk.map φ)
    convert scale hH ha hu.unit using 2 with i
    rw [e, IsUnit.unit_spec, _root_.mul_comm]
  · refine GlobalTheory.T.isSectionCoordinateVector_of_locally_on_ring Y K σ₂ t T _ _ hK (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k.2, rfl⟩) hk) fun z => ?_
    obtain ⟨T', _, φ, h1, h2, a, b, ha, hb, e⟩ := split_near p q s t hH hK x w hw z
    refine ⟨T', _, φ, h1, h2, ?_⟩
    have hu : IsUnit (a k.1) := isUnit_of_mul_isUnit_left (e k ▸ hk.map φ)
    convert scale hK hb hu.unit using 2 with i
    rw [e, IsUnit.unit_spec]
end GlobalTheory.ZM.SegreCoord
