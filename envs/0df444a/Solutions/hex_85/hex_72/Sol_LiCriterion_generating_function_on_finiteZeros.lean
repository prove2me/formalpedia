-- Prove2me | solution 1 for LiCriterion.generating_function_on_finiteZeros
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:37.904214+00:00
-- url     : https://prove2.me/submissions/70afcd91-1dd4-4066-be9e-58bc0bd67f95

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_88.hex_25.Thm_LiCriterion_generating_function_on_finset
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (T : Finset NontrivialZero) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let S : Finset ℂ := T.image (fun ρ => ρ.val)
      let fS := fun s => ∏ c ∈ S, (1 - s/c)
      let φS := fun w => fS (1/(1-w))
      logDeriv φS z
        = ∑ c ∈ S, (1/(1 - z) - 1/((1 - 1/c) - z)) := by
  classical
  -- Define the projected complex set
  let S : Finset ℂ := T.image (fun ρ => ρ.val)
  -- Show 0 ∉ S and 1 ∉ S
  have hS0 : (0 : ℂ) ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨ρ, hρT, hval⟩
    exact (NontrivialZero.ne_zero ρ) (by simp [hval])
  have hS1 : ∀ c ∈ S, c ≠ (1 : ℂ) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨ρ, hρT, rfl⟩
    exact NontrivialZero.ne_one ρ
  -- Apply the finite lemma on S
  have hfin := generating_function_on_finset S hS0 (by
    intro c hc; exact hS1 c hc)
  -- Repackage the statement in the local let-bindings
  filter_upwards [hfin] with z hz
  simp only at hz
  have :
      let fS := fun s => ∏ c ∈ S, (1 - s/c)
      let φS := fun w => fS (1/(1-w))
      logDeriv φS z
        = ∑ c ∈ S, (1/(1 - z) - 1/((1 - 1/c) - z)) := by
    intro fS φS; simpa [fS, φS, one_div] using hz
  simpa using this
end LiCriterion
