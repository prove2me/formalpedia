-- Prove2me | solution 1 for GlobalTheory.IntegralGerm.coeff_of_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:19:11.833808+00:00
-- url     : https://prove2.me/submissions/47f08ad3-1d7f-4982-ac37-5ce280d3f7fb

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_bd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffOfJet
import Theorems.hex_93.hex_12.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_eq_zero_of_mem
import Theorems.hex_56.hex_2a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_psTrunc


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.IntegralGerm
namespace GlobalTheory.IntegralGerm
theorem _root_.solution {V F κ : Type} [CommRing V] [CommRing F] (g : V →+* F) [Fintype κ] [DecidableEq κ]
    (f : MvPowerSeries κ F) (e : κ →₀ ℕ) {n : ℕ} (c : Fin n → F) (a : Fin n → Jet V κ e.degree)
    (h : psJet e.degree f = ∑ i, algebraMap F (Jet F κ e.degree) (c i) * jetCoef g κ e.degree (a i)) :
    ∃ b : Fin n → V, MvPowerSeries.coeff e f = ∑ i, c i * g (b i) := by
  choose p hp using fun i => Ideal.Quotient.mk_surjective (a i)
  refine ⟨fun i => MvPolynomial.coeff e (p i), ?_⟩
  have h1 : psJet e.degree f = Ideal.Quotient.mk _ (∑ i, MvPolynomial.C (c i) * MvPolynomial.map g (p i)) := by
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hp]
    rfl
  rw [psJet, Ideal.Quotient.eq] at h1
  have h2 := GermFun.coeff_eq_zero_of_mem h1 (Nat.lt_succ_self _)
  rw [MvPolynomial.coeff_sub, GermFun.coeff_psTrunc _ _ _ le_rfl, sub_eq_zero] at h2
  rw [h2, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
end GlobalTheory.IntegralGerm
