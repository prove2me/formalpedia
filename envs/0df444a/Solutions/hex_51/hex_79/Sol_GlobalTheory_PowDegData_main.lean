-- Prove2me | solution 1 for GlobalTheory.PowDegData.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:20.64266+00:00
-- url     : https://prove2.me/submissions/b6f50de5-87b7-4c5b-a82f-69efb961b557

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MapsAtIdIsoPow
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymBox
import Definitions.hex_10.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TauBimultPow
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInProdOfIsPowDeg
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Theorems.hex_2a.hex_8f.Thm_GlobalTheory_PowDegData_psiIn_of_component
import Theorems.hex_35.hex_d2.Thm_GlobalTheory_PowDegPre_exists_pow
import Theorems.hex_e0.hex_91.Thm_GlobalTheory_PsiEvenBox_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_QBox_main
import Theorems.hex_b5.hex_9b.Thm_GlobalTheory_TauBimultBox_tauBimult_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowDegData
namespace GlobalTheory.PowDegData
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (j : ℕ), ∃ D' : DegData R I, Nonempty (IsPowDeg D'.toPre D.toPre j) := by
  intro hG R _ _ I D j
  obtain ⟨D', ⟨pD⟩⟩ := GlobalTheory.PowDegPre.exists_pow R D.toPre j
  refine ⟨⟨D', GlobalTheory.PsiEvenBox.main hG R j D.toPre D' pD D.psi_even,
    GlobalTheory.TauBimultBox.tauBimult_pow hG R j D.toPre D' pD D.tau_bimult, fun x hx => ?_, fun n => ?_⟩, ⟨pD⟩⟩
  · have : pD.xe x ≠ 0 := fun h => hx (pD.xe.map_eq_zero_iff.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    exact psiIn_of_component D pD x I i (D.psi_pos _ hi)
  · have hf : (Set.pi Set.univ fun _ : Fin j => {χ : D.toPre.X | ¬ D.toPre.PsiIn χ (I ^ n)}).Finite :=
      Set.Finite.pi fun _ => D.psi_tendsto n
    refine (hf.preimage pD.xe.injective.injOn).subset fun x hx i _ hi => ?_
    exact hx (psiIn_of_component D pD x _ i hi)
end GlobalTheory.PowDegData
