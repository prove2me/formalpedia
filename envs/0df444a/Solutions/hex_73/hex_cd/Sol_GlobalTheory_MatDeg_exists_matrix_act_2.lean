-- Prove2me | solution 2 for GlobalTheory.MatDeg.exists_matrix_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:32.7646+00:00
-- url     : https://prove2.me/submissions/348af947-e77e-4e27-9898-fc9e647733cf

import Mathlib
import Definitions.hex_ec.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPowerStatement
import Definitions.hex_37.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBalAdd
import Definitions.hex_5c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointBalancedPowerLiftStatement
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBalOfSubsingleton
import Theorems.hex_a2.hex_49.Thm_GlobalTheory_MatDeg_c_sum
import Theorems.hex_b9.hex_08.Thm_GlobalTheory_MatDeg_comp_prod
import Theorems.hex_aa.hex_57.Thm_GlobalTheory_MatDeg_act_add
import Theorems.hex_42.hex_01.Thm_GlobalTheory_MatDeg_act_zero
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_MatDeg_tauBal_of_subsingleton
import Theorems.hex_52.hex_de.Thm_GlobalTheory_MatrixAction_act_add
import Theorems.hex_4a.hex_4a.Thm_GlobalTheory_MatrixAction_act_zero
import Theorems.hex_94.hex_55.Thm_GlobalTheory_T_exists_matrix_order_action_on_power
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_T_rosati_adjoint_balanced_power_lift
import Theorems.hex_08.hex_8b.Thm_GlobalTheory_TauBalAdd_tauBal_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MatDeg
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.MatDeg
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ) (D D' : DegPre R) (pD : IsPowDeg D' D j), D.TauBimult → D'.TauBimult → ∀ (O : Type) [Ring O] [StarRing O] [Module O D.X] (ιD : D.OAct O), ∃ (_ : Module (Matrix (Fin j) (Fin j) O) D'.X) (ι' : D'.OAct (Matrix (Fin j) (Fin j) O)), (∀ (m : (Matrix (Fin j) (Fin j) O)) (x : D'.X) (i : Fin j), pD.xe (m • x) i = ∑ l, m i l • pD.xe x l) ∧ (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ι'.onB.act m ≫ pD.pw.pr i = ∏ l, pD.pw.pr l ≫ ιD.onB.act (m i l)) := by
  intro hG R _ _ j D D' pD hB hB' O _ _ _ ιD
  obtain ⟨ρ, hρ⟩ := GlobalTheory.T.exists_matrix_order_action_on_power _ D.P D'.P j pD.pw pD.w pD.w_gen ⟨D'.P.L, D'.rig, D'.P.isLB, D'.rig_gen⟩ rfl
    ⟨D'.cub⟩ O ιD.onB
  letI : Module (Matrix (Fin j) (Fin j) O) (Fin j → D.X) := Matrix.Module.matrixModule
  letI mD : Module (Matrix (Fin j) (Fin j) O) D'.X := pD.xe.module _
  have hx : ∀ (m : Matrix (Fin j) (Fin j) O) (x : D'.X) (i : Fin j),
      pD.xe (m • x) i = ∑ l, m i l • pD.xe x l := fun m x i => by
    have : m • x = pD.xe.symm (m • pD.xe x) := rfl
    rw [this, AddEquiv.apply_symm_apply]; rfl
  have hc : ∀ (m : Matrix (Fin j) (Fin j) O) (x : D'.X), D'.c (m • x) = D'.c x ≫ ρ.act m := fun m x => by
    apply pD.pw.lim.hom_ext
    rintro ⟨i⟩
    show D'.c (m • x) ≫ pD.pw.pr i = (D'.c x ≫ ρ.act m) ≫ pD.pw.pr i
    rw [pD.c_pr, hx, c_sum, Category.assoc, hρ, comp_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [ιD.c_lin, ← Category.assoc, pD.c_pr]
  have hs : ∀ (i l : Fin j) (a : O) (y : D'.X),
      Matrix.single i l a • y = pD.xe.symm (Pi.single i (a • pD.xe y l)) := fun i l a y => by
    apply pD.xe.injective
    rw [AddEquiv.apply_symm_apply]
    funext s
    rw [hx, Finset.sum_eq_single l (fun b _ hb => by rw [Matrix.single_apply_of_col_ne _ _ hb.symm, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : s = i
    · subst h; simp
    · rw [Matrix.single_apply_of_row_ne (Ne.symm h), zero_smul, Pi.single_eq_of_ne h]
  have hp : ∀ (i l : Fin j) (a : O) (s : Fin j), ρ.act (Matrix.single i l a) ≫ pD.pw.pr s =
      if s = i then pD.pw.pr l ≫ ιD.onB.act a else 1 := fun i l a s => by
    rw [hρ, Finset.prod_eq_single l (fun b _ hb => by
      rw [Matrix.single_apply_of_col_ne _ _ hb.symm, act_zero, MonObj.comp_one])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : s = i
    · subst h; simp
    · rw [Matrix.single_apply_of_row_ne (Ne.symm h), act_zero, MonObj.comp_one, if_neg h]
  have hel : ∀ (i l : Fin j) (a : O), D'.TauBal (ρ.act (Matrix.single i l a)) (ρ.act (star (Matrix.single i l a)))
      (fun y => Matrix.single i l a • y) (fun y => star (Matrix.single i l a) • y) := fun i l a => by
    have e : star (Matrix.single i l a) = Matrix.single l i (star a) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
    haveI := ιD.onB.hom a
    haveI := ιD.onB.hom (star a)
    rw [e, funext (hs i l a), funext (hs l i (star a))]
    exact GlobalTheory.T.rosati_adjoint_balanced_power_lift hG R j D D' pD hB (ιD.onB.act a) (ιD.onB.act (star a)) (fun y => a • y) (fun y => star a • y)
      (ιD.c_lin a) (ιD.c_lin (star a)) (ιD.onB.rosati a) (ιD.tau_bal a) _ _ i l (hp i l a) (hp l i (star a))
  refine ⟨mD, ⟨ρ, hc, fun m => ?_⟩, hx, hρ⟩
  induction m using Matrix.induction_on' with
  | h_zero =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · haveI : Subsingleton D'.X := pD.xe.toEquiv.subsingleton
      exact tauBal_of_subsingleton D' _ _ _ _
    · have := hel ⟨0, hj⟩ ⟨0, hj⟩ 0
      rwa [Matrix.single_zero] at this
  | h_add p q hp hq =>
    haveI := ρ.hom p
    haveI := ρ.hom q
    haveI := ρ.hom (star p)
    haveI := ρ.hom (star q)
    have := GlobalTheory.TauBalAdd.tauBal_add hG R D' hB' _ _ _ _ _ _ _ _ (hc p) (hc (star p)) (hc q) (hc (star q))
      (ρ.rosati p) (ρ.rosati q) hp hq
    rw [star_add, act_add, act_add, funext (add_smul p q), funext (add_smul (star p) (star q))]
    exact this
  | h_std_basis i l a => exact hel i l a
end GlobalTheory.MatDeg
