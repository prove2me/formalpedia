-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.ampFrames_triv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:37.24608+00:00
-- url     : https://prove2.me/submissions/043239ca-0be6-4770-9e56-1f65c3565a8f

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
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Theorems.hex_10.hex_c9.Thm_GlobalTheory_LN_Model_bijective_fst
import Theorems.hex_04.hex_b8.Thm_GlobalTheory_Models_FamTest_basisAlong_one
import Theorems.hex_63.hex_8f.Thm_GlobalTheory_Models_FamTest_lin_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.LN
variable {Z : Scheme.{0}} (G : Over Z) (N : ℕ)
theorem solution [IsAffine Z] [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] :
    Nonempty (AmpFrames G (Inh.trivLB G.left) N) := by
  refine ⟨⟨Inh.trivLB Z, Inh.trivLB_isLB Z, fun z => ?_, 1, fun _ => oneSec _ _, fun _ _ => oneSec _ _, 0, 0,
    fun i j => ⟨1, 1, ⟨oneSec _ _, lin_one G 1 _, lin_one G 1 _⟩, fun k => ⟨oneSec _ _, lin_one G N _, ?_⟩, ?_⟩,
    fun i V _ _ _ hV χ _ => ?_⟩⟩
  · have hD : nonzeroLocus (oneSec (fun _ : Fin 1 => 𝟙 Z) (fun _ => ((1 : ℕ) : ℤ))) = ⊤ := by
      apply top_unique
      intro x _
      simp only [nonzeroLocus, oneSec, Scheme.basicOpen_one]
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨fun _ => PUnit.unit, Set.mem_iInter.2 fun _ => trivial⟩
    exact ⟨1, oneSec _ _, le_rfl, hD ▸ trivial, hD ▸ isAffineOpen_top Z⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    have e : ∀ {R : Type} [CommRing R], (fun k' : Fin 1 => (1 : GL (Fin 1) R).val 0 k') = fun _ => 1 := by
      intro R _
      funext k'
      obtain rfl : k' = 0 := Subsingleton.elim _ _
      simp
    rw [e]
    exact lin_one G N _
  · rw [zpow_zero, zpow_zero, _root_.one_mul]
    exact map_one _
  · have := hV.1
    exact ⟨basisAlong_one G 1 _ (GlobalTheory.LN.Model.bijective_fst G _), basisAlong_one G N _ (GlobalTheory.LN.Model.bijective_fst G _)⟩
