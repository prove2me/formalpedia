-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.exists_scale_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:02.262189+00:00
-- url     : https://prove2.me/submissions/12f66e43-e114-4c8a-9f2a-68876a2cb57b

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.GeoActCompare
theorem _root_.solution {E : Type} [Field E] [NumberField E]
    (A : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) (hA : A ≠ 0) (M : ℕ) (hM : 0 < M) :
    ∃ (t a₀ : E) (m : NumberField.RingOfIntegers E), a₀ ∈ A ∧ (1 : E) = M * algebraMap _ E m + t * a₀ ∧
      ∀ a ∈ A, ∃ b : NumberField.RingOfIntegers E, t * a = algebraMap _ E b := by
  have hM' : (M : E) ≠ 0 := by exact_mod_cast hM.ne'
  have hle : FractionalIdeal.spanSingleton (NumberField.RingOfIntegers E)⁰ (M : E) ≤ 1 := by
    rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff]
    exact ⟨M, map_natCast _ _⟩
  obtain ⟨t, ht⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq hle
    (FractionalIdeal.spanSingleton_ne_zero_iff.2 hM') hA
  have h1 : (1 : E) ∈ (1 : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) := FractionalIdeal.one_mem_one _
  rw [← ht, FractionalIdeal.mem_add] at h1
  obtain ⟨x, hx, y, hy, e⟩ := h1
  obtain ⟨m, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hx
  obtain ⟨a₀, ha₀, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hy
  refine ⟨t, a₀, m, ha₀, by rw [← e, Algebra.smul_def, mul_comm (M : E)], fun a ha => ?_⟩
  have : t * a ∈ (1 : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E) := by
    rw [← ht, FractionalIdeal.mem_add]
    exact ⟨0, FractionalIdeal.zero_mem _, _, FractionalIdeal.mem_singleton_mul.2 ⟨a, ha, rfl⟩, zero_add _⟩
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 this
  exact ⟨b, hb.symm⟩
end GlobalTheory.GeoActCompare
