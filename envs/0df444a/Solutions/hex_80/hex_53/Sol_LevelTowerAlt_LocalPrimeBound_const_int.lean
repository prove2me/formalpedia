-- Prove2me | solution 1 for LevelTowerAlt.LocalPrimeBound.const_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:19.595153+00:00
-- url     : https://prove2.me/submissions/637fa4e7-a9c4-47e1-bc6f-b3c58f4de20f

import Mathlib
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_3a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PRootsOfUnityValuation
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
import Theorems.hex_d1.hex_80.Thm_P2M_GroundTheory_Heights__Heights_RootsOfUnityValuation_one_sub_pow_associated_33a809d88cd3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {L : Type} [Field L] [NumberField L]
namespace LevelTowerAlt.LocalPrimeBound
theorem _root_.solution {p : ℕ} (hp : p.Prime) {r : L} (h2 : p = 2 → r = 4) (hodd : p ≠ 2 → IsPrimitiveRoot (r + 1) p) :
    ∃ k : 𝓞 L, algebraMap (𝓞 L) L k = r ∧ k ≠ 0 ∧
      Real.log (Ideal.absNorm (Ideal.span {k})) ≤ Module.finrank ℚ L * (2 * (Real.log p / ((p : ℝ) - 1))) := by
  have hnormZ : ∀ m : ℕ, Ideal.absNorm (Ideal.span {(m : 𝓞 L)}) = m ^ Module.finrank ℚ L := by
    intro m
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)) m, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Int.natAbs_pow]
    simp
  have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : 0 ≤ Real.log p / ((p : ℝ) - 1) := div_nonneg (Real.log_nonneg hp1.le) (by linarith)
  by_cases h2' : p = 2
  · subst h2'
    refine ⟨4, ?_, ?_, ?_⟩
    · rw [h2 rfl]
      exact map_ofNat _ 4
    · intro h
      have h4 := congrArg (algebraMap (𝓞 L) L) h
      rw [map_ofNat, map_zero] at h4
      norm_num at h4
    · rw [show (4 : 𝓞 L) = ((4 : ℕ) : 𝓞 L) by norm_num, hnormZ, Nat.cast_pow, Real.log_pow]
      have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h4]
      norm_num
  · have hζ : IsPrimitiveRoot (r + 1) p := hodd h2'
    let ζ : 𝓞 L := ⟨r + 1, hζ.isIntegral hp.pos⟩
    have hζ' : IsPrimitiveRoot ζ p :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) hζ RingOfIntegers.coe_injective
    refine ⟨ζ - 1, ?_, sub_ne_zero.2 (hζ'.ne_one hp.one_lt), ?_⟩
    · rw [map_sub, map_one]
      exact add_sub_cancel_right r 1
    · have hassoc := GroundTheory.Heights₂.Heights.RootsOfUnityValuation.one_sub_pow_associated hp hζ'
      have hsp : Ideal.span {ζ - 1} = Ideal.span {1 - ζ} := by
        rw [← neg_sub, Ideal.span_singleton_neg]
      have hN : Ideal.absNorm (Ideal.span {ζ - 1}) ^ (p - 1) = p ^ Module.finrank ℚ L := by
        rw [← hnormZ, ← Ideal.span_singleton_eq_span_singleton.2 hassoc, ← Ideal.span_singleton_pow,
          map_pow, hsp]
      have hNr : (Ideal.absNorm (Ideal.span {ζ - 1}) : ℝ) ^ (p - 1) = (p : ℝ) ^ Module.finrank ℚ L := by
        exact_mod_cast hN
      have hlog := congrArg Real.log hNr
      rw [Real.log_pow, Real.log_pow, Nat.cast_sub hp.one_le, Nat.cast_one] at hlog
      have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hL : Real.log (Ideal.absNorm (Ideal.span {ζ - 1})) =
          Module.finrank ℚ L * (Real.log p / ((p : ℝ) - 1)) := by
        rw [← mul_div_assoc, eq_div_iff hpos.ne']
        linear_combination hlog
      rw [hL]
      exact mul_le_mul_of_nonneg_left (by linarith) hd
end LevelTowerAlt.LocalPrimeBound
