-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.subsingleton_negOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:30.332899+00:00
-- url     : https://prove2.me/submissions/ecd0349f-2931-4936-b951-e9f971a9e9be

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_d1.hex_37.Thm_GlobalTheory_LB_SheafModel_genericPt_mem
import Theorems.hex_8f.hex_37.Thm_GlobalTheory_LB_SheafModel_exists_form
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_ProjSpace_formOn_zero
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_61.hex_bb.Thm_GlobalTheory_ProjSpace_resG_formOn
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] [IsDomain R]
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution : Subsingleton Γ(toMod (negOne R), ⊤) := by
  refine subsingleton_of_forall_eq 0 fun s => (globalEquiv _).injective ?_
  rw [map_zero]
  generalize globalEquiv _ s = σ
  obtain ⟨n, f, hf, ef⟩ := exists_form R 0 (σ.f true)
  obtain ⟨m, g, hg, eg⟩ := exists_form R 1 (σ.f false)
  let W : (PSpace R 1).Opens := chart R 1 0 ⊓ chart R 1 1
  have h₀ : W ≤ chart R 1 0 := inf_le_left
  have h₁ : W ≤ chart R 1 1 := inf_le_right
  have e : resG _ h₀ (σ.f true) = ratioOn W 1 h₁ 0 * resG _ h₁ (σ.f false) := σ.compat true false
  rw [ef, eg, resG_formOn, resG_formOn] at e
  have e' := congrArg (ProjFrac.ev (grading R 1) W (genericPt R)
    ⟨genericPt_mem R (X_ne_zero 0), genericPt_mem R (X_ne_zero 1)⟩) e
  rw [map_mul] at e'
  change Localization.mk f _ = Localization.mk (MvPolynomial.X 0) _ * Localization.mk g _ at e'
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at e'
  obtain ⟨c, hc⟩ := e'
  have hc0 : (c : MvPolynomial (Fin 2) R) ≠ 0 := fun h => c.2 (h ▸ zero_mem _)
  have key : MvPolynomial.X 1 * MvPolynomial.X 1 ^ m * f =
      MvPolynomial.X 0 ^ n * (MvPolynomial.X 0 * g) := mul_left_cancel₀ hc0 hc
  have hf0 : f = 0 := by
    by_contra hne
    have hd := congrArg (degreeOf 0) key
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp [hne] at key
    rw [← pow_succ', ← mul_assoc, ← pow_succ, degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hne,
      degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hg0, degreeOf_pow_eq _ _ _ (X_ne_zero _),
      degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X_self, degreeOf_X_of_ne (by decide)] at hd
    have := (degreeOf_le_totalDegree f 0).trans hf.totalDegree_le
    omega
  have hg0 : g = 0 := by
    subst hf0
    simpa using key
  subst hf0 hg0
  refine f_injective (funext ?_)
  rintro (_ | _)
  · exact eg.trans formOn_zero
  · exact ef.trans formOn_zero
end GlobalTheory.LB.SheafModel
