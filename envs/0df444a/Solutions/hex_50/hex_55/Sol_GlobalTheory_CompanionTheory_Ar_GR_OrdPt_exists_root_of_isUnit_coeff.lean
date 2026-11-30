-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdPt.exists_root_of_isUnit_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:11.884042+00:00
-- url     : https://prove2.me/submissions/3a148d77-cf9d-4224-8c83-9e73e69be5e5

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_fd.hex_21.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAbelianVarietyPTorsion
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some


section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
section Lucas
variable {F : Type} [Field F]
end Lucas
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open Polynomial
section Nodal
variable {k : Type} [Field k]
end Nodal
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open Polynomial
section Root
variable {C : Type} [Field C] (v : Valuation C NNReal)
private theorem coeff_prod_lt (S : Multiset C) (hS : ∀ r ∈ S, 1 < v r) :
    v ((S.map fun r => X - Polynomial.C r).prod.coeff 0) ≠ 0 ∧
      ∀ d, 0 < d → v ((S.map fun r => X - Polynomial.C r).prod.coeff d) <
        v ((S.map fun r => X - Polynomial.C r).prod.coeff 0) := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d hd => ?_⟩
    simp [Polynomial.coeff_one, hd.ne']
  | cons r S ih =>
    obtain ⟨h0, h1⟩ := ih fun r' h' => hS r' (Multiset.mem_cons_of_mem h')
    have hr : 1 < v r := hS r (Multiset.mem_cons_self r S)
    set h := (S.map fun r => X - Polynomial.C r).prod with hh
    have hpos : 0 < v (h.coeff 0) := pos_iff_ne_zero.mpr h0
    have hc0 : (((r ::ₘ S).map fun r => X - Polynomial.C r).prod).coeff 0 = -r * h.coeff 0 := by
      rw [Multiset.map_cons, Multiset.prod_cons, ← hh, sub_mul]
      simp [Polynomial.coeff_X_mul_zero]
    have hcd : ∀ d, (((r ::ₘ S).map fun r => X - Polynomial.C r).prod).coeff (d + 1) =
        h.coeff d - r * h.coeff (d + 1) := by
      intro d
      rw [Multiset.map_cons, Multiset.prod_cons, ← hh, sub_mul]
      simp [Polynomial.coeff_X_mul]
    have hv0 : v (-r * h.coeff 0) = v r * v (h.coeff 0) := by
      rw [map_mul, Valuation.map_neg]
    rw [hc0, hv0]
    refine ⟨mul_ne_zero (by positivity) h0, fun d hd => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.succ_eq_add_one, hcd]
    have a1 : v (h.coeff d) ≤ v (h.coeff 0) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd'
      · exact le_rfl
      · exact (h1 d hd').le
    have a2 : v (h.coeff 0) < v r * v (h.coeff 0) := lt_mul_of_one_lt_left hpos hr
    refine (Valuation.map_sub v _ _).trans_lt (max_lt (a1.trans_lt a2) ?_)
    rw [map_mul]
    exact mul_lt_mul_of_pos_left (h1 _ (Nat.succ_pos d)) (by positivity)
end Root
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open Polynomial IsLocalRing
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
end

set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open Polynomial
variable {C : Type} [Field C] (v : Valuation C NNReal)
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
theorem _root_.solution [IsAlgClosed C] {R : Type} [CommRing R] [Algebra R C]
    (hv : v.Integers R) (f : R[X]) {d : ℕ} (hd : 0 < d) (hu : IsUnit (f.coeff d)) :
    ∃ x : R, (f.map (algebraMap R C)).eval (algebraMap R C x) = 0 := by
  by_contra hno
  push_neg at hno
  set g := f.map (algebraMap R C) with hg
  have hgd : v (g.coeff d) = 1 := by
    rw [hg, Polynomial.coeff_map]
    exact hv.one_of_isUnit hu
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hgd
    simp at hgd
  have hS : ∀ r ∈ g.roots, 1 < v r := by
    intro r hr
    by_contra hle
    obtain ⟨x, rfl⟩ := hv.exists_of_le_one (not_lt.mp hle)
    exact hno x ((mem_roots hg0).mp hr)
  obtain ⟨h0, h1⟩ := coeff_prod_lt v g.roots hS
  have hfac : Polynomial.C g.leadingCoeff * (g.roots.map fun r => X - Polynomial.C r).prod = g :=
    (IsAlgClosed.splits g).eq_prod_roots.symm
  have hlc : v g.leadingCoeff ≠ 0 := by
    simpa using hg0
  have e : ∀ j, v (g.coeff j) = v g.leadingCoeff *
      v ((g.roots.map fun r => X - Polynomial.C r).prod.coeff j) := by
    intro j
    conv_lhs => rw [← hfac, Polynomial.coeff_C_mul]
    rw [map_mul]
  have hlt : v (g.coeff d) < v (g.coeff 0) := by
    rw [e, e]
    exact mul_lt_mul_of_pos_left (h1 d hd) (pos_iff_ne_zero.mpr hlc)
  have hle : v (g.coeff 0) ≤ 1 := by
    rw [hg, Polynomial.coeff_map]
    exact hv.map_le_one _
  rw [hgd] at hlt
  exact absurd hlt (not_lt.mpr hle)
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
