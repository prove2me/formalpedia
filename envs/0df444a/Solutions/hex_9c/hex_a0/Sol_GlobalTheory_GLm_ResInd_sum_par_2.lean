-- Prove2me | solution 2 for GlobalTheory.GLm.ResInd.sum_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:07:32.606929+00:00
-- url     : https://prove2.me/submissions/6bacd753-b4ee-4c9e-a50d-904b4405e4b0

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Theorems.hex_c3.hex_07.Thm_GlobalTheory_GLm_ResInd_coe_toG
import Theorems.hex_e5.hex_e5.Thm_GlobalTheory_GLm_ResInd_toG_coe
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution (a b n : ℕ) (hn : n = a + b) (Φ : Gn g a → Gn g b → ℂ) :
    (∑ x : Gn g n, if InPar a (x : Mt g n) then
      Φ (toG (tl a (x : Mt g n))) (toG (br a b (x : Mt g n))) else 0) =
      (g : ℂ) ^ (a * b) * ∑ h₁, ∑ h₂, Φ h₁ h₂ := by
  obtain ⟨-, -, hU, -, hcard, -⟩ := GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g a b n hn
  have key : ∀ x : Gn g n, (if InPar a (x : Mt g n) then
      Φ (toG (tl a (x : Mt g n))) (toG (br a b (x : Mt g n))) else 0) =
      ∑ h₁ : Gn g a, ∑ h₂ : Gn g b, if (InPar a (x : Mt g n) ∧ tl a (x : Mt g n) = (h₁ : Mt g a) ∧
        br a b (x : Mt g n) = (h₂ : Mt g b)) then Φ h₁ h₂ else 0 := by
    intro x
    by_cases hx : InPar a (x : Mt g n)
    · rw [if_pos hx]
      obtain ⟨u1, u2⟩ := hU x hx
      rw [Finset.sum_eq_single (toG (tl a (x : Mt g n)))]
      · rw [Finset.sum_eq_single (toG (br a b (x : Mt g n)))]
        · rw [if_pos ⟨hx, (coe_toG u1).symm, (coe_toG u2).symm⟩]
        · intro h₂ _ hne
          rw [if_neg]
          rintro ⟨-, -, hb⟩
          apply hne
          rw [hb, toG_coe]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · intro h₁ _ hne
        apply Finset.sum_eq_zero
        intro h₂ _
        rw [if_neg]
        rintro ⟨-, ht, -⟩
        apply hne
        rw [ht, toG_coe]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro h₁ _
      apply Finset.sum_eq_zero
      intro h₂ _
      rw [if_neg]
      rintro ⟨hp, -⟩
      exact hx hp
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring
end GlobalTheory.GLm.ResInd
