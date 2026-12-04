-- Prove2me | solution 1 for GlobalTheory.KS.Model.nontrivial_of_artinQE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:55:08.263762+00:00
-- url     : https://prove2.me/submissions/8fc8d1a4-0c11-44f1-b6d3-64a902c465fa

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
noncomputable section
open GlobalTheory GlobalTheory.KS
open GlobalTheory.KS.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
variable (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E]
namespace GlobalTheory.KS.Model
theorem _root_.solution (F : Type) [Field F] [Algebra ℚ_[l] F] (h : ArtinQE l F) :
    Nontrivial (HE l F (Spec (CommRingCat.of ℂ)) (0 : ℕ)) := by
  obtain ⟨e, -⟩ := h
  have e0 := e _ (𝟙 (Spec (CommRingCat.of ℂ))) 0
  haveI : Unique (GlobalTheory.CxPts (𝟙 (Spec (CommRingCat.of ℂ))) (RingHom.id ℂ)) :=
    { default := ⟨_, Category.comp_id _⟩
      uniq := fun y => Subtype.ext ((Category.comp_id _).symm.trans y.2) }
  have iso := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} F) (ModuleCat.of F F)
    (TopCat.of (GlobalTheory.CxPts (𝟙 (Spec (CommRingCat.of ℂ))) (RingHom.id ℂ)))
  have iso2 := iso ≪≫ coproductUniqueIso _
  have : Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) 0).obj (ModuleCat.of F F)).obj
      (TopCat.of (GlobalTheory.CxPts (𝟙 (Spec (CommRingCat.of ℂ))) (RingHom.id ℂ)))) :=
    iso2.toLinearEquiv.toEquiv.nontrivial
  exact e0.toEquiv.nontrivial
end GlobalTheory.KS.Model
