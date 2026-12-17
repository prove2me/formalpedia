-- Prove2me | solution 1 for GlobalTheory.T.generic_degree_eq_flag_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:32:13.031872+00:00
-- url     : https://prove2.me/submissions/1f12f07f-705c-45f1-9d00-b468f346c46a

import Mathlib
import Definitions.hex_a5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreeEqFlagDegree
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_99.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreeEqFlagDegreeStatement
import Theorems.hex_a4.hex_fa.Thm_GlobalTheory_FlagDegChecked_flag_gdeg_eq_degFl_checked
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → GlobalTheory.Published.ArDegree → ∀ (ι : Type) [Fintype ι] (N : ℕ) (n : ι × Fin N → ℤ), gdeg (comb (GlobalTheory.FlagZ.grLine (ι := ι) (N := N)) n) (dimFl ι N) = degFl ι N (lin (fun x => (n x : ℝ)) ^ dimFl ι N) := by
  first | exact @GlobalTheory.FlagDegChecked.flag_gdeg_eq_degFl_checked | exact GlobalTheory.FlagDegChecked.flag_gdeg_eq_degFl_checked | (intros; apply GlobalTheory.FlagDegChecked.flag_gdeg_eq_degFl_checked <;> assumption)
end _root_.GlobalTheory.T
