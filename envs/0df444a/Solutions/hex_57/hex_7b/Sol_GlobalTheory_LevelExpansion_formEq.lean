-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.formEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:41:20.398378+00:00
-- url     : https://prove2.me/submissions/75b9fc0e-69f9-43af-bf38-117da1b0aaad

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.LevelExpansion
theorem _root_.solution (k : ℕ) (α : D.X) :
    FormEq (Sum.elim (fun _ : Fin 1 => 𝟙 _ ≫ g.pG.left) (D.Oφ g.pG α))
      (Sum.elim (fun _ => (k : ℤ)) (fun a => - Oinvε a))
      (fun a => g.pG.left ≫ D.famφB α a) (DegPre.famε k) := by
  intro U _ h
  have e : ∀ a, g.pG.left ≫ D.Oφ (𝟙 _) α a = D.Oφ g.pG α a := fun a => by
    rw [WeightPf.Oφ_comp, Category.comp_id]
  have e₀ : g.pG.left ≫ D.famφB α 0 = g.pG.left := Category.comp_id _
  have e₁ : g.pG.left ≫ D.famφB α 1 = D.Oφ g.pG α 0 := e 0
  have e₂ : g.pG.left ≫ D.famφB α 2 = D.Oφ g.pG α 1 := e 1
  have e₃ : g.pG.left ≫ D.famφB α 3 = D.Oφ g.pG α 3 := e 3
  have e₄ : D.Oφ g.pG α 2 = g.pG.left := rfl
  rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_one]
  simp only [Sum.elim_inl, Sum.elim_inr, Category.id_comp, e₀, e₁, e₂, e₃, e₄]
  change h _ ^ (k : ℤ) * (h _ ^ (1 : ℤ) * h _ ^ (-1 : ℤ) * h _ ^ (-1 : ℤ) * h _ ^ (1 : ℤ)) =
    h _ ^ ((k : ℤ) - 1) * h _ ^ (1 : ℤ) * h _ ^ (-1 : ℤ) * h _ ^ (1 : ℤ)
  rw [sub_eq_add_neg, zpow_add]
  ac_rfl
end GlobalTheory.LevelExpansion
