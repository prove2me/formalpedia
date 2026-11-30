-- Prove2me | solution 1 for GlobalTheory.CompleteBaseExpansion.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:29.563744+00:00
-- url     : https://prove2.me/submissions/df9f93a6-2037-4152-826f-d796eb7cfcbd

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_c1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePower
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_4b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBase
import Theorems.hex_4a.hex_45.Thm_GlobalTheory_CompleteBaseExpansion_pull_le
import Theorems.hex_e1.hex_b2.Thm_GlobalTheory_CompleteBaseExpansion_exists_in
import Theorems.hex_85.hex_ea.Thm_GlobalTheory_CompleteBaseExpansion_exists_out
import Theorems.hex_7e.hex_02.Thm_GlobalTheory_CompleteBaseExpansion_gs_eq_of_sval
import Theorems.hex_4d.hex_6f.Thm_GlobalTheory_AbProj_isProjBy_of_isPullback
import Theorems.hex_3a.hex_15.Thm_GlobalTheory_BaseExpansionExists_thickMap_fst
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.CompleteBaseExpansion
open GlobalTheory.BaseExpansionExists
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
namespace GlobalTheory.CompleteBaseExpansion
theorem _root_.solution (hS : SecAlgSt) (hI : IsAdicComplete I R) (D : DegPre R) (k : ℕ) (α : D.X)
    (f : ∀ e, LB.Sec (LB.LinComb D.P.L (fun i => (D.prBe I e).left ≫ D.famφB α i) (DegPre.famε k)))
    (hf : ∀ e z J, Good D.P.L z J → sval (f (e + 1)) (thickMap R I e D.P.A) z J = sval (f e) (𝟙 _) z J) :
    ∃ s : LB.Sec (LB.LinComb D.P.L (D.famφB α) (DegPre.famε k)),
      ∀ e z J, Good D.P.L z J → sval s (D.prBe I e).left z J = sval (f e) (𝟙 _) z J := by
  choose f' hf' using fun e => exists_in (φ := D.famφB α) (fstG I e D.P.A).left (f e)
  obtain ⟨s', hs', -⟩ := hS R I hI D.P.A D.P.isAb.smooth
    (AbProj.isProjBy_of_isPullback D.P (IsPullback.id_horiz _)) _ (DVR.linComb_isLB _ D.P.isLB _ _) f'
    fun e z J hJ => by
      refine (hf' _ _ _ z _ (hJ.mem (fun _ : PUnit => (fstG I (e + 1) D.P.A).left) _)).trans
        (Eq.trans ?_ (hf' _ _ _ z _ (hJ.mem (fun _ : PUnit => (fstG I e D.P.A).left) _)).symm)
      have E : thickMap R I e D.P.A ≫ (fstG I (e + 1) D.P.A).left = 𝟙 _ ≫ (fstG I e D.P.A).left :=
        (thickMap_fst e).trans (Category.id_comp _).symm
      beta_reduce
      rw [E]
      exact gs_eq_of_sval D.P.isLB _ _ _ _ (fun i => (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ D.famφB α i) E).trans (Category.assoc _ _ _))) z (hf e z) _
        (pull_le _ _ (hJ.mem (fun _ : PUnit => (fstG I e D.P.A).left) _))
  obtain ⟨s₁, hs₁⟩ := exists_out (𝟙 _) s'
  obtain ⟨s, hs⟩ := exists_sec D.P.isLB (φ' := D.famφB α) (ε' := DegPre.famε k)
    (fun U _ h => by simp only [Category.id_comp]) s₁
  refine ⟨s, fun e z J hJ => (hs _ _ z J hJ).trans ((hs₁ _ _ z _ (hJ.mem _ _)).trans ?_)⟩
  have hN : Good (LB.LinComb D.P.L (D.famφB α) (DegPre.famε k)) z (fun ψ i => J (ψ ≫ D.famφB α i)) :=
    fun ψ => hJ.mem _ ψ
  refine Eq.trans ?_ ((hs' e z _ hN).trans
    ((hf' _ _ _ z _ (hN.mem (fun _ : PUnit => (fstG I e D.P.A).left) _)).trans ?_))
  · exact (sval_of s' _ z _ _ (fun _ => funext fun i => congrArg J (Category.assoc _ _ _))).symm
  · exact (sval_of (f e) _ z J _ (fun i => congrArg J (Category.assoc _ _ _).symm)).symm
end GlobalTheory.CompleteBaseExpansion
