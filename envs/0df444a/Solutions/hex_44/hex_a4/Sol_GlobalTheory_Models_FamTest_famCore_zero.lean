-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.famCore_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:36.334473+00:00
-- url     : https://prove2.me/submissions/e68711de-cf2b-4b26-9e3a-3e5da9986609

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
import Theorems.hex_de.hex_c9.Thm_GlobalTheory_Models_FamTest_fullObj_zero
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_Models_FamTest_hom_comp_eSec
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_Models_FamTest_lbIso_triv
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_Models_Inhab_isProjOver_id
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_exists_sabMap_of_lbIso
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
namespace GlobalTheory.Models.Inhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.Models.Inhab
end
end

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
variable {S : Scheme.{0}} {s : S ⟶ Sp (RZ H n N)} {t : SAB H S} {lv}
theorem solution (h₁ : Out.Laws) (h₂ : Out.Laws2) (H : Host E) (n N : ℕ) :
    FamCore (Test.zeroDatum H) (𝟙 (Sp (RZ H n N))) (Inhab.zeroTriple H _) (fun _ => 1) := by
  refine ⟨inferInstance, inferInstance, ?_, inferInstance, fullObj_zero _, fun S s t lv hr _ hf h => ?_,
    fun k _ x _ _ _ _ e _ _ => by simpa using e⟩
  · obtain ⟨M, i, a, b⟩ := Inhab.isProjOver_id (RZ H n N)
    exact ⟨M, i, inferInstance, inferInstance, b⟩
  refine ⟨s, ⟨Category.comp_id _, ?_⟩, fun f hf => (Category.comp_id f).symm.trans hf.1⟩
  have e := hom_comp_eSec h₁ h₂ h
  have he : eSec t.G ≫ t.G.hom = 𝟙 S := Over.w η[t.G]
  have : IsIso t.G.hom := ⟨eSec t.G, e, he⟩
  have gp : IsGrpPullback t.G (Inhab.zeroTriple H (Sp (RZ H n N))).G s (t.G.hom ≫ s) := by
    have : IsIso (Inhab.zeroTriple H (Sp (RZ H n N))).G.hom := inferInstanceAs (IsIso (𝟙 _))
    refine ⟨IsPullback.of_vert_isIso ⟨Category.comp_id _⟩, fun T x y x₀ y₀ _ _ => ?_⟩
    exact (Category.comp_id _).symm.trans ((Over.w (x₀ * y₀)).trans (Over.w_assoc (x * y) s).symm)
  obtain ⟨c, hc⟩ := gen_chartPull (chartPullSec t.PP.L (eSec t.G) t.G.hom e) t.PP.rig t.PP.rigGen
  obtain ⟨ν, hν⟩ := exists_sabMap_of_lbIso E H _ _ (Inhab.zeroTriple H _) t s (t.G.hom ≫ s)
    ⟨hr, by rw [Inhab.abLocus_eq_univ _ h.proper]; exact Set.subset_univ _⟩ gp
    (fun a => (Over.w_assoc (t.act.act a) s).trans (Category.comp_id _).symm) (lbIso_triv _ _ c hc)
  refine ⟨ν, fun a => ?_⟩
  rw [hν]
  exact (Over.w_assoc (lv a) s).trans ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (s ≫ ·) ((Over.w (1 : 𝟙_ (Over (Sp (RZ H n N))) ⟶ 𝟙_ _)).symm.trans (Category.comp_id _)))))
