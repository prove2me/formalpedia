-- Prove2me | solution 1 for GlobalTheory.AmpleModel.not_isGenerated_dual_O1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:47.957168+00:00
-- url     : https://prove2.me/submissions/221a0c25-83e8-4e9e-a8cc-4d71e6a0dba1

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Theorems.hex_1a.hex_f5.Thm_GlobalTheory_AmpleModel_locus_dual_O1_pow
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LBGerm GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
variable (K : Type) [Field K] (N : ℕ)
namespace GlobalTheory.AmpleModel
theorem _root_.solution : ¬ IsGenerated (CechPic.dual (O1 K 1)) := fun h => by
  obtain ⟨t, ht⟩ := h.exists_mem (genericPt K 1)
  rw [← nonzeroLocus_secToPow t le_rfl, locus_dual_O1_pow K le_rfl] at ht
  exact ht
end GlobalTheory.AmpleModel
