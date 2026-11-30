-- Prove2me | solution 1 for GlobalTheory.ZH.TorsFrame.mem_O_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:40.84576+00:00
-- url     : https://prove2.me/submissions/391024ba-8977-45c1-b14e-475064044aef

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
import Definitions.hex_02.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSection
import Theorems.hex_3c.hex_52.Thm_GlobalTheory_ZH_RatModel_isIntegrallyClosed_O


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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsFrame
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
namespace GlobalTheory.ZH.TorsFrame
theorem _root_.solution (hn : IsNormalScheme M.Z) {z : M.Z} {e : Ω} {m : ℕ} (hm : 0 < m) (h : e ^ m ∈ M.O z) :
    e ∈ M.O z := by
  have := RatModel.isIntegrallyClosed_O hn z
  have h1 : IsIntegral (M.O z) (e ^ m) := isIntegral_algebraMap (R := M.O z) (x := ⟨_, h⟩)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.of_pow hm h1)
  exact hy ▸ y.2
end GlobalTheory.ZH.TorsFrame
