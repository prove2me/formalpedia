-- Prove2me | solution 1 for GlobalTheory.HDUniq.height_cdom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:39.73216+00:00
-- url     : https://prove2.me/submissions/cc9a15e0-9704-4804-aeea-c689f350e77b

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_4d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactHighestWeightUniqueOfIrreducible
import Theorems.hex_0a.hex_b2.Thm_GlobalTheory_HDUniq_height_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HDUniq
theorem solution {n : ℕ} {ε : Fin n → Bool} {μ Λ : Fin n → ℝ} (h : PI.UpqRep.CDom ε μ Λ) :
    height n (Λ - μ) ≤ 0 ∧ (height n (Λ - μ) = 0 → Λ = μ) := by
  obtain ⟨c, hc, e⟩ := h
  have hval : height n (Λ - μ) = ∑ a, ∑ b, (c a b : ℝ) * ((a : ℝ) - (b : ℝ)) := by
    rw [e, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, height_root, smul_eq_mul]
  have term : ∀ a b, (c a b : ℝ) * ((a : ℝ) - (b : ℝ)) ≤ 0 ∧
      ((c a b : ℝ) * ((a : ℝ) - (b : ℝ)) = 0 → c a b = 0) := by
    intro a b
    by_cases h0 : c a b = 0
    · simp [h0]
    · have hab : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast (hc a b h0).1
      have hpos : (0 : ℝ) < c a b := by exact_mod_cast Nat.pos_of_ne_zero h0
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith), fun h => ?_⟩
      exact absurd h (mul_neg_of_pos_of_neg hpos (by linarith)).ne
  refine ⟨?_, fun h0 => ?_⟩
  · rw [hval]; exact Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => (term a b).1
  · rw [hval] at h0
    have hz : ∀ a b, c a b = 0 := by
      intro a b
      have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun a _ =>
        Finset.sum_nonpos fun b _ => (term a b).1).1 h0 a (Finset.mem_univ _)
      exact (term a b).2 ((Finset.sum_eq_zero_iff_of_nonpos fun b _ => (term a b).1).1 h1 b
        (Finset.mem_univ _))
    rw [← sub_eq_zero, e]
    simp [hz]
