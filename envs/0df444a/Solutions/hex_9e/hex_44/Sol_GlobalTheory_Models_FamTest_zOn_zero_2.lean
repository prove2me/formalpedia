-- Prove2me | solution 2 for GlobalTheory.Models.FamTest.zOn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:24.451582+00:00
-- url     : https://prove2.me/submissions/6e1b59bf-cfeb-4d3f-9d81-81a902861617

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_Models_FamTest_ampFrames_triv
import Theorems.hex_ee.hex_df.Thm_GlobalTheory_Models_FamTest_zOn_self
import Theorems.hex_4a.hex_5d.Thm_GlobalTheory_Models_Inhab_good_zeroTriple
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_Models_Inhab_isProjOver_id
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Xo : ∀ l : Level H, Moduli D l} {n N : ℕ}
namespace GlobalTheory.Models.FamTest
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (m : ℕ) (W : (Sp O).Opens)
    (hW : (W : Set (Sp O)).Nonempty) :
    ∃ X : ZOn (𝟙 (Sp O)) (Inhab.zeroTriple H (Sp O)) m, X.Z = Sp O ∧ X.W = W := by
  have hq : IsQProjOver ((Inhab.zeroTriple H (Sp O)).G.hom ≫ 𝟙 _) := by
    obtain ⟨M, i, h₁, h₂⟩ := Inhab.isProjOver_id O
    have := h₁
    exact ⟨M, i, (inferInstance : IsImmersion i), (inferInstance : QuasiCompact i), h₂.trans (Category.id_comp _).symm⟩
  have : IsProper (𝟙_ (Over (Sp O))).hom := inferInstanceAs (IsProper (𝟙 _))
  have : Flat (𝟙_ (Over (Sp O))).hom := inferInstanceAs (Flat (𝟙 _))
  have : Smooth (𝟙_ (Over (Sp O))).hom := inferInstanceAs (Smooth (𝟙 _))
  have : GeometricallyConnected (𝟙_ (Over (Sp O))).hom := (Out.Inh.zeroPolAV _).isAb.geomConnected
  have : GeometricallyIntegral (𝟙_ (Over (Sp O))).hom :=
    geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres _
  exact zOn_self _ _ m (ZJ.isNormalScheme_sp O) (Inhab.isProjOver_id O) inferInstance hq (Inhab.good_zeroTriple _) W
    (W.isOpen.dense hW) (ampFrames_triv (𝟙_ (Over (Sp O))) _)
end GlobalTheory.Models.FamTest
