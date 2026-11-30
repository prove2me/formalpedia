-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.eOm_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:28.156078+00:00
-- url     : https://prove2.me/submissions/cc4dd535-dbd7-41c9-909e-fa46e662980b

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_KroneckerCongruence_ent_ofSL
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution (X : Tower Ω ε) (M : ℕ) (f : X.K) (hf : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) f = f)
    (r : ℚ) (hr : (X.exp f).coeff r ≠ 0) : eOm ε (r * M) = 1 := by
  let γ : SL(2, ℤ) := ⟨!![1, (M : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma M := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [γ]
  have h := X.exp_upper (ofSL γ) (by rw [ent_ofSL]; simp [γ]) f r
  rw [hf γ hγ, ent_ofSL, ent_ofSL, ent_ofSL] at h
  simp [γ] at h
  have h2 : (eOm ε (r * M) - 1) * (X.exp f).coeff r = 0 := by rw [sub_mul, ← h]; ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 hr
end GlobalTheory.KroneckerCongruence
