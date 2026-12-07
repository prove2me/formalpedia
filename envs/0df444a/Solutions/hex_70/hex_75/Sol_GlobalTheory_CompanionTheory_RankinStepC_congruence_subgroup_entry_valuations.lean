-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.congruence_subgroup_entry_valuations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:58.372988+00:00
-- url     : https://prove2.me/submissions/b328899a-971a-45a2-9ada-33db27475296

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_7e.hex_0c.Thm_GlobalTheory_CompanionTheory_RankinStepC_Pv_lt_one
import Theorems.hex_25.hex_69.Thm_GlobalTheory_CompanionTheory_RankinStepC_mem_pow_mul
import Theorems.hex_b3.hex_f1.Thm_GlobalTheory_CompanionTheory_RankinStepC_val_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinStepC
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) F} {d : Fˣ} (h : GammaZeroLevelMembership n x d) :
    valuation F (x 0 0) = 1 ∧ valuation F (x 1 1) = 1 ∧ valuation F (x 0 1) ≤ 1 ∧
      valuation F (x 1 0) ≤ Pv F ^ n ∧ valuation F (x 1 0) < 1 := by
  obtain ⟨hint, hlow, -⟩ := h
  have hdet := val_det hint
  have he := ((mem_integralGL_iff F 2).1 hint).1
  have e : ∀ i j, valuation F (x i j) ≤ 1 := fun i j => (Valuation.mem_integer_iff _ _).1 (he i j)
  have h10 : valuation F (x 1 0) ≤ Pv F ^ n := (mem_pow_mul n _).1 hlow
  have h10' : valuation F (x 1 0) < 1 :=
    h10.trans_lt (pow_lt_one₀ zero_le Pv_lt_one (by omega))
  have hsm : valuation F (x 0 1 * x 1 0) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (e 0 1)).trans_lt h10'
  have hprod : valuation F (x 0 0) * valuation F (x 1 1) = 1 := by
    rw [← map_mul]
    have hx : x 0 0 * x 1 1 = x.val.det + x 0 1 * x 1 0 := by
      rw [Matrix.det_fin_two]
      ring
    rw [hx, Valuation.map_add_eq_of_lt_left _ (by rw [hdet]; exact hsm), hdet]
  refine ⟨le_antisymm (e 0 0) ?_, le_antisymm (e 1 1) ?_, e 0 1, h10, h10'⟩
  · rw [← hprod]
    exact mul_le_of_le_one_right' (e 1 1)
  · rw [← hprod]
    exact mul_le_of_le_one_left' (e 0 0)
end GlobalTheory.CompanionTheory.RankinStepC
