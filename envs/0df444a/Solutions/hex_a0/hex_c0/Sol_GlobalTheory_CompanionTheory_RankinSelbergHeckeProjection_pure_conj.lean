-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.pure_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:55.91371+00:00
-- url     : https://prove2.me/submissions/f87965d3-c4c0-4d27-b661-4a6dce406c3a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
theorem _root_.solution {k N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} (hp : Pure k N χ a) {p : ℕ} (pp : p.Prime)
    (hN : ¬ p ∣ N) (hχ : ‖χ p‖ = 1) : χ p * conj (a p) = a p := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a p) ^ 2 - 4 * (χ p * (p : ℂ) ^ (k - 1))) (n := 2) (by norm_num)
  set α : ℂ := (a p + z) / 2 with hα
  set β : ℂ := (a p - z) / 2 with hβ
  have hs : α + β = a p := by rw [hα, hβ]; ring
  have hm : α * β = χ p * (p : ℂ) ^ (k - 1) := by
    rw [hα, hβ]; linear_combination (-1 / 4 : ℂ) * hz
  have hn := hp p pp hN α β hs hm
  have hQ0 : ((p : ℂ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast pp.ne_zero)
  have hnorm : ‖α‖ * ‖β‖ = (p : ℝ) ^ (k - 1) := by
    rw [← norm_mul, hm, norm_mul, hχ, one_mul, norm_pow, Complex.norm_natCast]
  have hA : α * conj α = (p : ℂ) ^ (k - 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
    nth_rewrite 2 [hn]
    rw [hnorm]; push_cast; rfl
  have hB : β * conj β = (p : ℂ) ^ (k - 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
    nth_rewrite 1 [← hn]
    rw [hnorm]; push_cast; rfl
  have e1 : β = χ p * conj α := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-β) * hA + conj α * hm
  have e2 : α = χ p * conj β := by
    apply mul_left_cancel₀ hQ0
    linear_combination (-α) * hB + conj β * hm
  rw [← hs, map_add, mul_add, ← e1, ← e2, add_comm]
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
