-- Prove2me | solution 1 for P2M_GlobalTheory_ProjOrigin_chart__mem_chart_iff_8811e6acb4b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:42:04.207499+00:00
-- url     : https://prove2.me/submissions/457df7ba-e7ca-4f4d-9f02-8a2411dce00b

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonemptyOffCharts
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjOrigin
open ProjSpace
namespace GlobalTheory.ProjOrigin
theorem _root_.solution (R : Type) [CommRing R] (N : ℕ) (i : Fin (N + 1)) (j : {j // j ≠ i})
    (p : Sp (MvPolynomial {j // j ≠ i} R)) :
    chartι R N i p ∈ chart R N j.1 ↔ (X j : MvPolynomial {j // j ≠ i} R) ∉ p.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (grading R N) (X_mem R N i) one_pos (X_mem R N j.1) one_pos
  have e : awayToPoly R N i (HomogeneousLocalization.Away.isLocalizationElem (X_mem R N i) (X_mem R N j.1))
      = X j := by
    refine (awayToPoly_mk R N i _ _ _).trans ?_
    rw [pow_one, dehom_X_of_ne]
  rw [← e]
  exact (congrArg (spMap (awayToPoly R N i) p ∈ ·) h).to_iff
end GlobalTheory.ProjOrigin
