-- Prove2me | solution 1 for GlobalTheory.DualCon.Step.comap_ne_bot_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:27:58.277312+00:00
-- url     : https://prove2.me/submissions/3525b8be-7a13-485a-ba12-263e3bbf05f4

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_06.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeBisStatement
import Definitions.hex_a1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeOfSqZeroStatement
import Definitions.hex_77.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeNoetherianInducStatement
import Definitions.hex_0a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeGrpPullbackIffStatement
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeOfLocalStatement
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_9f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenAffineOpenMeetingFibresGrpSchemeStatement
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenMeetingFibresPullbackSpecRingHomStatement
import Definitions.hex_da.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeNoetherianInducBis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon GlobalTheory.DualCon.Step
namespace GlobalTheory.DualCon.Step
theorem _root_.solution {R : Type} [CommRing R] (f : R) (J' : Ideal (Localization.Away f)) (h : J' ≠ ⊥) :
    J'.comap (algebraMap R (Localization.Away f)) ≠ ⊥ := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) y
  have hx : algebraMap R (Localization.Away f) x ∈ J' := by
    rw [← IsLocalization.mk'_spec (Localization.Away f) x s]
    exact J'.mul_mem_right _ hy
  have hx0 : algebraMap R (Localization.Away f) x ≠ 0 := by
    intro h0
    apply hy0
    rw [IsLocalization.mk'_eq_zero_iff]
    exact (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ x).1 h0
  intro hb
  have : x ∈ J'.comap (algebraMap R (Localization.Away f)) := hx
  rw [hb, Submodule.mem_bot] at this
  exact hx0 (by rw [this, map_zero])
end GlobalTheory.DualCon.Step
