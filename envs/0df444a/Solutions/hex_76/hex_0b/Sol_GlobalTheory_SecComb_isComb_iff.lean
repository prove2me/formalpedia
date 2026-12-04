-- Prove2me | solution 1 for GlobalTheory.SecComb.isComb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:32:40.571872+00:00
-- url     : https://prove2.me/submissions/5b3683bb-ab0d-4fa1-a2e5-0a894f638831

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_96.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreSectionLinearCombExistsUniqueThetaAction
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TestFibre
noncomputable section
open GlobalTheory GlobalTheory.SecComb
variable {R : Type} [CommRing R] [IsDomain R] (A : PolAV (Spec (CommRingCat.of (FractionRing R))))
  {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.SecComb
theorem _root_.solution {J : Type} [Fintype J] (s : J → SecA A F k) (b : J → F) (t : SecA A F k) :
    IsComb A s b t ↔ (SecM.ofSec A.A t : SecM A.A A.L (k : ℤ) (TFK (R := R) F)) =
      ∑ l, cF R (b l) • SecM.ofSec A.A (s l) := by
  have e : ∀ j, ((∑ l, cF R (b l) • SecM.ofSec A.A (s l) : SecM A.A A.L (k : ℤ) (TFK (R := R) F)).1 j) =
      ∑ l, liftFun A.A _ (cF R (b l)) * (s l).f j := fun j => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  exact ⟨fun H => Subtype.ext (funext fun j => (H j).trans (e j).symm),
    fun H j => (congrFun (congrArg Subtype.val H) j).trans (e j)⟩
end GlobalTheory.SecComb
