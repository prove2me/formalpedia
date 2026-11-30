-- Prove2me | solution 1 for GlobalTheory.PrincipalNumerics.symB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:32.453611+00:00
-- url     : https://prove2.me/submissions/916e3a1a-397f-41ba-aab2-3bb84302ca0c

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsBasisOfIsField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_4c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStdSympZmod
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalPolarisationVolumeFormSymmetricAmple
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_exists_gen_neg_of_sym
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div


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
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.PrincipalNumerics
variable {K : Type} [Field K]
namespace GlobalTheory.PrincipalNumerics
theorem _root_.solution (hG : Out.GlobalFnsSt) (P : Out.PolAV (Sp K)) : SymB P.L := by
  obtain ⟨u, hu⟩ := exists_gen_neg_of_sym hG P.isAb P.isLB P.sym
  have le : ∀ j : (PUnit → P.L.ι) × P.L.ι, (P.L.pull (GrpObj.inv : P.A ⟶ P.A).left).U j.1 ⊓ P.L.U j.2 ≤
      LB.wchart P.L (![(GrpObj.inv : P.A ⟶ P.A).left, 𝟙 P.A.left] : Fin 2 → _) ![j.1 PUnit.unit, j.2] :=
    fun j y hy => Set.mem_iInter.2 fun k => by
      fin_cases k
      exacts [Set.mem_iInter.1 hy.1 PUnit.unit, hy.2]
  refine gen_chartPull (h := 𝟙 _) (A' := LB.div (P.L.pull (GrpObj.inv : P.A ⟶ P.A).left) P.L)
    (A := LB.LinComb P.L (K := Fin 2) ![(GrpObj.inv : P.A ⟶ P.A).left, 𝟙 P.A.left] ![1, -1])
    ⟨fun j => ![j.1 PUnit.unit, j.2], le, fun y j j' hj hj' => ?_⟩ u hu
  refine (gm_div P.L (P.L.pull (GrpObj.inv : P.A ⟶ P.A).left) (𝟙 _) y j j' ⟨hj, hj'⟩).trans
    (Eq.trans ?_ (gm_linComb P.L _ _ (𝟙 _) y _ _ (le j hj) (le j' hj')).symm)
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (Fin.prod_univ_two _).symm
  · exact (gm_pull_g P.L _ _ y j.1 j'.1 hj.1 hj'.1).trans (zpow_one _).symm
  · exact (zpow_neg_one _).symm
end GlobalTheory.PrincipalNumerics
