-- Prove2me | solution 1 for GlobalTheory.PowJets.exists_basis_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:23:44.669034+00:00
-- url     : https://prove2.me/submissions/18311cf0-d6fa-4c47-917c-6167634f3989

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_de.hex_77.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RoundingSum
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Definitions.hex_d4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValFinProdGen
import Definitions.hex_26.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowFrame
import Definitions.hex_5f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatementStatement
import Definitions.hex_b7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalJetsPowerProductStatement
import Definitions.hex_8c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetsOnCopiesOfCompatibleFrames
import Theorems.hex_66.hex_48.Thm_GlobalTheory_PowJets_exists_position_basis
import Theorems.hex_e7.hex_2a.Thm_GlobalTheory_PowJets_sum_single_add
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.PowJets
namespace GlobalTheory.PowJets
theorem _root_.solution {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n r : ℕ} (xe : X' ≃+ (Fin n → X))
    (Q : X → ℤ) (h0 : Q 0 = 0) (hQ : ∀ x, 0 ≤ Q x) (Φ M0 : ℝ) (b : Module.Basis (Fin r) ℤ X)
    (hΦ : ∀ j, (Q (b j) : ℝ) ≤ Φ) (hM : ∀ j z, |((Q (b j + z) - Q (b j) - Q z : ℤ) : ℝ)| ≤ M0 * Q z) :
    ∃ (r' : ℕ) (b' : Module.Basis (Fin r') ℤ X'), (∀ j, (sumQ xe Q (b' j) : ℝ) ≤ Φ) ∧
      ∀ j w, |((sumQ xe Q (b' j + w) - sumQ xe Q (b' j) - sumQ xe Q w : ℤ) : ℝ)| ≤ max M0 0 * sumQ xe Q w := by
  obtain ⟨r', b', hb⟩ := exists_position_basis xe b
  have e1 : ∀ k i j, xe (b' k) = Pi.single i (b j) → sumQ xe Q (b' k) = Q (b j) := fun k i j h => by
    have := sum_single_add Q i (b j) 0
    simpa [sumQ, h, h0] using this
  refine ⟨r', b', fun k => ?_, fun k w => ?_⟩
  · obtain ⟨i, j, h⟩ := hb k
    rw [e1 k i j h]
    exact hΦ j
  · obtain ⟨i, j, h⟩ := hb k
    have e2 : sumQ xe Q (b' k + w) = sumQ xe Q w + (Q (b j + xe w i) - Q (xe w i)) := by
      unfold sumQ
      rw [map_add, h]
      exact sum_single_add Q i (b j) (xe w)
    have e3 : sumQ xe Q (b' k + w) - sumQ xe Q (b' k) - sumQ xe Q w = Q (b j + xe w i) - Q (b j) - Q (xe w i) := by
      rw [e1 k i j h, e2]; ring
    have e4 : Q (xe w i) ≤ sumQ xe Q w :=
      Finset.single_le_sum (f := fun k => Q (xe w k)) (fun k _ => hQ _) (Finset.mem_univ i)
    rw [e3]
    refine (hM j _).trans (mul_le_mul (le_max_left _ _) (by exact_mod_cast e4) (by exact_mod_cast hQ _) (le_max_right _ _))
end GlobalTheory.PowJets
