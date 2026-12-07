-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.continuous_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:39.540722+00:00
-- url     : https://prove2.me/submissions/84db7f19-82c1-4c78-8ba2-2fef94dd593e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
import Theorems.hex_43.hex_20.Thm_GlobalTheory_CompanionTheory_RankinUnfold_continuous_unipotentGL2
import Theorems.hex_e7.hex_5a.Thm_GlobalTheory_CompanionTheory_RankinUnfold_continuous_diagGL2
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution : Continuous fun p : KA × Jd × Jd × 𝔸[ℚ] => pt p.2.2.2 p.2.2.1 p.2.1 p.1.1 := by
  unfold pt
  have h1 : Continuous fun p : KA × Jd × Jd × 𝔸[ℚ] => (uni2 p.2.2.2 : G2) :=
    continuous_unipotentGL2.comp (by fun_prop)
  have h2 : Continuous fun p : KA × Jd × Jd × 𝔸[ℚ] => (dg2 p.2.2.1 1 : G2) :=
    continuous_diagGL2.comp (f := fun p : KA × Jd × Jd × 𝔸[ℚ] => (p.2.2.1, (1 : Jd))) (by fun_prop)
  have h3 : Continuous fun p : KA × Jd × Jd × 𝔸[ℚ] => (dg2 p.2.1 p.2.1 : G2) :=
    continuous_diagGL2.comp (f := fun p : KA × Jd × Jd × 𝔸[ℚ] => (p.2.1, p.2.1)) (by fun_prop)
  have h4 : Continuous fun p : KA × Jd × Jd × 𝔸[ℚ] => (p.1.1 : G2) :=
    continuous_subtype_val.comp continuous_fst
  exact ((h1.mul h2).mul h3).mul h4
end GlobalTheory.CompanionTheory.RankinUnfold
