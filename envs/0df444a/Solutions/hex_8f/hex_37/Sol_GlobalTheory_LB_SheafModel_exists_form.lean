-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:08:18.422897+00:00
-- url     : https://prove2.me/submissions/3468dc6b-f927-48ae-bba8-6ef23473f0f8

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_b1.hex_8b.Thm_GlobalTheory_ProjFrac_awayToSection_mk
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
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
omit [IsDomain R]
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution (i : Fin 2) (a : Γ(PSpace R 1, chart R 1 i)) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin 2) R) (hf : f.IsHomogeneous n),
      a = formOn (chart R 1 i) i le_rfl n f hf := by
  obtain ⟨p, rfl⟩ := (chartAlgEquiv R 1 i).surjective a
  obtain ⟨n, f, hf, e⟩ :=
    HomogeneousLocalization.Away.mk_surjective _ (X_mem R 1 i) (polyToAway R 1 i p)
  refine ⟨n, f, by simpa using hf, ?_⟩
  rw [chartAlgEquiv_apply, ← e, ProjFrac.awayToSection_mk]
  exact ProjFrac.frac_eq rfl
end GlobalTheory.LB.SheafModel
