-- Prove2me | solution 1 for GlobalTheory.ArcOfModel.genVal_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:28:07.473923+00:00
-- url     : https://prove2.me/submissions/14d6e038-02a1-4eab-b49b-2d28a39fc033

import Mathlib
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_ArcOfModel_isLift_prim
import Theorems.hex_a7.hex_a2.Thm_GlobalTheory_AnArc_H_F
import Theorems.hex_1f.hex_c2.Thm_GlobalTheory_AnArc_H_def
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_6b.hex_72.Thm_GlobalTheory_FrameValue_ahFactor_zero
import Theorems.hex_47.hex_58.Thm_GlobalTheory_FrameValue_const_of_norm_periodic
import Theorems.hex_83.hex_1d.Thm_GlobalTheory_FrameValue_differentiable_genVal
import Theorems.hex_3a.hex_f4.Thm_GlobalTheory_FrameValue_genVal_add_period
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_FrameValue_genVal_corr
import Theorems.hex_46.hex_39.Thm_GlobalTheory_FrameValue_genVal_one
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_FrameValue_genVal_pull
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_GtDict_ex_zero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open FrameValue ToricDict
open scoped CategoryTheory.Obj
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {B : Over (Sp ℂ)} [GrpObj B] {L : LB B.left}
  {u : HolUnif B L A.gB} (hL : L.IsLB) (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩)
  {w : O} {f : B ⟶ B} (hf : ∀ z, u.ex (A.F w z) = u.ex z ≫ f)
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
include ah hf
namespace GlobalTheory.ArcOfModel
theorem _root_.solution (hw : w + star w = 1)
    (t : LB.Gen (LB.LinComb L (K := Fin 4) ![(padd B (𝟙 _) f).left, 𝟙 B.left, f.left, (toUnit B ≫ η[B]).left]
      ![1, -2, -1, 2])) (ht : t.IsGen) (h₀ : LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ t (eSec B)) (LB.oneGen L))
    (z : Fin A.gB → ℂ) : genVal u hL t (u.ex z).left ![z + A.F w z, z, A.F w z, 0] = 1 := by
  have dF : Differentiable ℂ (A.F w) := (LinearMap.toContinuousLinearMap (A.F w)).differentiable
  have hd : Differentiable ℂ fun z => genVal u hL t (u.ex z).left ![z + A.F w z, z, A.F w z, 0] := by
    have := differentiable_genVal hL ht (𝟙 _) (q := id) differentiable_id (z := fun z => ![z + A.F w z, z, A.F w z, 0])
      (fun k => by fin_cases k <;> simp <;> fun_prop) (fun z => by rw [id, Category.comp_id]; exact isLift_prim hf z)
    simpa only [id, Category.comp_id] using this
  have key : ∀ z m, A.H (A.F w z) m = A.H z m - A.H z (A.F w m) := fun z m => by
    rw [A.H_F, eq_sub_iff_add_eq, ← A.H_add_right, ← LinearMap.add_apply, ← map_add, add_comm, hw, map_one]
    rfl
  have hc := const_of_norm_periodic u hd (fun l z => by
    let m : A.abelian₂ := ⟨l, lam.le l.2⟩
    let l' : u.Λ := ⟨A.F w l, lam.ge (A.F_mem w _ m.2)⟩
    have e₂ : ![z + l + A.F w (z + l), z + l, A.F w (z + l), 0] = fun k => ![z + A.F w z, z, A.F w z, 0] k +
        ((![l + l', l, l', 0] : Fin 4 → u.Λ) k : Fin A.gB → ℂ) := by
      funext k
      fin_cases k <;> simp [l']
      abel
    beta_reduce
    rw [show u.ex (z + l) = u.ex z by rw [u.ex_add, (u.ker l).2 l.2, _root_.mul_one], e₂,
      genVal_add_period hL ah t (isLift_prim hf z), norm_mul]
    refine (congrArg (· * _) ?_).trans (_root_.one_mul _)
    simp only [Fin.prod_univ_four, Matrix.cons_val, ahFactor_zero hL ah, one_zpow, _root_.mul_one]
    simp only [ahFactor, ← A.H_def, norm_mul, norm_zpow, A.chi_norm, _root_.one_mul]
    rw [← norm_zpow, ← norm_zpow, ← norm_zpow, ← norm_mul, ← norm_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
    refine (congrArg (fun x => ‖Complex.exp x‖) (a₂ := 0) ?_).trans (by simp)
    have k₁ := key z l
    have k₂ := key l l
    simp only [l', Submodule.coe_add, A.H_add_left, A.H_add_right]
    push_cast
    linear_combination (Real.pi : ℂ) * k₁ + (Real.pi / 2 : ℂ) * k₂)
  refine (hc z 0).trans ?_
  have e : (u.ex 0).left = 𝟙 (Sp ℂ) ≫ eSec B := by rw [ex_zero, Category.id_comp]; rfl
  have hz := isLift_prim hf 0
  rw [e] at hz ⊢
  rw [← genVal_pull, ← genVal_one (u := u) hL (𝟙 (Sp ℂ)) PEmpty.elim]
  refine genVal_corr hL h₀ (fun k => (Category.assoc _ _ _).symm.trans (hz k)) (fun k => k.elim) fun g => ?_
  simp [Fin.prod_univ_four, zpow_neg]
end GlobalTheory.ArcOfModel
