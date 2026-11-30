-- Prove2me | solution 1 for RootFieldNumerics.TF.deg_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:33.561202+00:00
-- url     : https://prove2.me/submissions/4abac82f-b5fc-435a-9928-838218342661

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Definitions.hex_91.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TestPolynomialShiftValues
import Theorems.hex_a0.hex_a0.Thm_RootFieldNumerics_TF_degFl_eq
import Theorems.hex_98.hex_9a.Thm_RootFieldNumerics_TF_mu_sub
import Theorems.hex_eb.hex_4b.Thm_Formalism_L2_Geo_flag_integral_kills_power_sums


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.TF
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open Formalism.L2.Geo.WeylPolynomialAlgebra Formalism.L2.Geo.BlockVandermondeForms
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics.TF
theorem _root_.solution (j n : ℕ) (G : RP Ψ N) :
    degFl (muSmall j ^ n * G) = degFl (Formalism.L2.Geo.a0Mu j ^ n * G) := by
  obtain ⟨c, hc⟩ := mu_sub (Ψ := Ψ) (N := N) j
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (muSmall j : RP Ψ N) (Formalism.L2.Geo.a0Mu j) n
  have e : (muSmall j : RP Ψ N) ^ n * G = Formalism.L2.Geo.a0Mu j ^ n * G + ∑ τ, pk τ 1 * (c * d * G) := by
    rw [← Finset.sum_mul]
    rw [hc] at hd
    linear_combination G * hd
  rw [e, degFl_eq, degFl_eq, map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro τ _
  exact Formalism.L2.Geo.flag_integral_kills_power_sums Ψ N τ 1 le_rfl _
end RootFieldNumerics.TF
