-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_lamConj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:53.885465+00:00
-- url     : https://prove2.me/submissions/a1fa3642-5a70-4502-a831-152ba6fb6d8e

import Definitions.hex_41.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrExistsSqInv
import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_97.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrLamConjEq
import Theorems.hex_d6.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_exists_scale
import Theorems.hex_7a.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_jL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution (hU : UniqInv) (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ)
    (Λ Λ₀ : AddSubgroup ℂ) (h2 : g2 Λ ∈ M) (h3 : g3 Λ ∈ M) (h1 : discr Λ = 1)
    (h0 : discr Λ₀ ≠ 0) (hjM : jL Λ ∈ M) (hj : ρ ⟨jL Λ, hjM⟩ = jL Λ₀) :
    ∃ c : ℂ, c ≠ 0 ∧ lamConj M ρ Λ = c • Λ₀ ∧ discr (c • Λ₀) = 1 := by
  set a : ℂ := ρ ⟨g2 Λ, h2⟩ with ha
  set b : ℂ := ρ ⟨g3 Λ, h3⟩ with hb
  have hdM : (⟨g2 Λ, h2⟩ : M) ^ 3 - 27 * (⟨g3 Λ, h3⟩ : M) ^ 2 = 1 := by
    apply M.val.injective
    rw [map_sub, map_mul, map_pow, map_pow, map_ofNat, map_one]
    exact h1
  have hab1 : a ^ 3 - 27 * b ^ 2 = 1 := by
    rw [ha, hb, ← map_pow, ← map_pow, ← map_ofNat ρ 27, ← map_mul, ← map_sub, hdM, map_one]
  have hjL : (⟨jL Λ, hjM⟩ : M) = 1728 * (⟨g2 Λ, h2⟩ : M) ^ 3 := by
    apply M.val.injective
    rw [map_mul, map_pow, map_ofNat]
    show jL Λ = 1728 * g2 Λ ^ 3
    rw [br_jL_eq, h1, div_one]
  have hj' : 1728 * a ^ 3 / (a ^ 3 - 27 * b ^ 2) = jL Λ₀ := by
    rw [hab1, div_one, ← hj, hjL, map_mul, map_pow, map_ofNat]
  obtain ⟨c, hc0, hc2, hc3⟩ := br_exists_scale Λ₀ h0 a b (by rw [hab1]; exact one_ne_zero) hj'
  have hd1 : discr (c • Λ₀) = 1 := by
    show g2 (c • Λ₀) ^ 3 - 27 * g3 (c • Λ₀) ^ 2 = 1
    rw [hc2, hc3, hab1]
  have hl2 : Formalism.MainNotions.TaylorLogMetric.liftM M (Formalism.MainNotions.TaylorLogMetric.g2 Λ) = ⟨g2 Λ, h2⟩ := dif_pos h2
  have hl3 : Formalism.MainNotions.TaylorLogMetric.liftM M (Formalism.MainNotions.TaylorLogMetric.g3 Λ) = ⟨g3 Λ, h3⟩ := dif_pos h3
  have hex : ∃ Λ' : AddSubgroup ℂ, Formalism.MainNotions.TaylorLogMetric.g2 Λ' = ρ (Formalism.MainNotions.TaylorLogMetric.liftM M (Formalism.MainNotions.TaylorLogMetric.g2 Λ)) ∧
      Formalism.MainNotions.TaylorLogMetric.g3 Λ' = ρ (Formalism.MainNotions.TaylorLogMetric.liftM M (Formalism.MainNotions.TaylorLogMetric.g3 Λ)) :=
    ⟨c • Λ₀, by rw [hl2]; exact hc2, by rw [hl3]; exact hc3⟩
  have hspec := Classical.epsilon_spec hex
  have hs2 : Formalism.MainNotions.TaylorLogMetric.g2 (lamConj M ρ Λ) = a := by
    exact hspec.1.trans (by rw [hl2])
  have hs3 : Formalism.MainNotions.TaylorLogMetric.g3 (lamConj M ρ Λ) = b := by
    exact hspec.2.trans (by rw [hl3])
  refine ⟨c, hc0, ?_, hd1⟩
  symm
  apply hU
  · show discr (c • Λ₀) ≠ 0
    rw [hd1]; exact one_ne_zero
  · rw [hs2]; exact hc2
  · rw [hs3]; exact hc3
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
