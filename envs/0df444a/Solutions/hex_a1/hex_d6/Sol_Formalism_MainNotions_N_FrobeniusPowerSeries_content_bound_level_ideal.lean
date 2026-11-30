-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.content_bound_level_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:05:02.118909+00:00
-- url     : https://prove2.me/submissions/09b98020-f809-471c-a723-42ba05d7d1ee

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal
import Theorems.hex_7e.hex_93.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_eO_pos
import Theorems.hex_86.hex_45.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ceil_le
import Theorems.hex_41.hex_41.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_dist_X_pow
import Theorems.hex_e5.hex_65.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_DESC
import Theorems.hex_1f.hex_ec.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_constant_le_rpow_of_three_le
import Theorems.hex_70.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isDist_p
import Theorems.hex_b5.hex_7a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_one_pow_mem_span_X_pow_mul_l_pow
import Theorems.hex_43.hex_c4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_succ
import Theorems.hex_9b.hex_e2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_V2
import Theorems.hex_a7.hex_d1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_l_eq_unit_mul_pow
import Theorems.hex_64.hex_fc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_mem_iff_le_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (w b₀ B s₁ : ℕ) (hw : 1 ≤ w) (hs₁ : 1 ≤ s₁)
    (hB : (b₀ + l - 1) / l + s₁ ≤ B)
    (h : P.p 2 ^ w * X ^ b₀ ∈ Ideal.span {C ϖ ^ (eO (O := O) l * s₁), P.p 1 ^ B}) :
    (s₁ : ℝ) ≤ max 0 ((w : ℝ) - ((B - ((b₀ + l - 1) / l + s₁ - 1) : ℕ) : ℝ) / l + 2 +
      Real.logb l w) := by
  have hl1 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  have hb₀ : b₀ ≤ l * ((b₀ + l - 1) / l) := ceil_le b₀ hl1
  generalize ha' : (b₀ + l - 1) / l = a' at hB hb₀ ⊢
  set k := eO (O := O) l * s₁ with hk
  obtain ⟨vl, hvl⟩ := l_eq_unit_mul_pow hϖ P.hl0

  obtain ⟨g₁, g₂, hg⟩ := Ideal.mem_span_pair.1 (P.p_one_pow_mem_span_X_pow_mul_l_pow hϖ a' s₁ hs₁)
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 h
  have hXa : (X : O⟦X⟧) ^ (l * a') = X ^ (l * a' - b₀) * X ^ b₀ := by
    rw [← pow_add, Nat.sub_add_cancel hb₀]
  have hCl : (C (l : O) : O⟦X⟧) ^ s₁ = C ((vl : O) ^ s₁) * C ϖ ^ k := by
    rw [hvl, map_mul, mul_pow, map_pow, map_pow, ← pow_mul, hk, mul_comm (eO (O := O) l) s₁, pow_mul]
  have hm1 : P.p 1 ^ (a' + s₁ - 1) * P.p 2 ^ w ∈ Ideal.span {C ϖ ^ k, P.p 1 ^ B} := by
    refine Ideal.mem_span_pair.2 ⟨g₁ * X ^ (l * a' - b₀) * α + C ((vl : O) ^ s₁) * g₂ * P.p 2 ^ w,
      g₁ * X ^ (l * a' - b₀) * β, ?_⟩
    rw [← hg, hXa, hCl]
    linear_combination (g₁ * X ^ (l * a' - b₀)) * hαβ

  have hm2 := V2 hϖ (P.isDist_p 1) (a' + s₁ - 1) B k (by omega) (P.p 2 ^ w) hm1

  have hp2 : P.p 2 = P.φ (P.p 1) := P.p_succ 1
  have hp1 : P.p 1 = P.φ X := P.p_succ 0
  have hm3 : P.p 1 ^ w ∈ Ideal.span {C ϖ ^ k, X ^ (B - (a' + s₁ - 1))} := by
    apply P.DESC hϖ
    rw [map_pow, map_pow, ← hp2, ← hp1]
    exact hm2

  have hB1 : 1 ≤ B - (a' + s₁ - 1) := by omega
  obtain ⟨hne, hle⟩ := P.constant_le_rpow_of_three_le hϖ (B - (a' + s₁ - 1)) w hB1 hw
  have hk' : (k : ℕ∞) ≤ cont ϖ (X ^ (B - (a' + s₁ - 1))) (P.p 1 ^ w) :=
    (mem_iff_le_cont hϖ (ContPA.dist_X_pow (B - (a' + s₁ - 1))).1 _ k).1 hm3
  obtain ⟨c', hc'⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hc'] at hk' hle
  have hkc : (k : ℝ) ≤ c' := by exact_mod_cast hk'
  rw [ENat.toNat_natCast] at hle
  have he : (1 : ℝ) ≤ eO (O := O) l := by exact_mod_cast eO_pos (O := O) P
  have : (eO (O := O) l : ℝ) * s₁ ≤ eO (O := O) l *
      max 0 ((w : ℝ) - ((B - (a' + s₁ - 1) : ℕ) : ℝ) / l + 2 + Real.logb l w) := by
    have : (k : ℝ) = (eO (O := O) l : ℝ) * s₁ := by rw [hk]; push_cast; ring
    linarith
  exact le_of_mul_le_mul_left this (by linarith)
end Formalism.MainNotions.N.FrobeniusPowerSeries
