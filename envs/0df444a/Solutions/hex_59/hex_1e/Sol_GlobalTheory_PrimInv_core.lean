-- Prove2me | solution 1 for GlobalTheory.PrimInv.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:46.136212+00:00
-- url     : https://prove2.me/submissions/6719bd63-c11a-4198-8fea-fe8f930ae4a0

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_0e.hex_2e.Thm_GlobalTheory_PrimInv_intS_mul
import Theorems.hex_38.hex_1c.Thm_GlobalTheory_PrimInv_intS_neg
import Theorems.hex_cd.hex_d6.Thm_GlobalTheory_PrimInv_intS_sub
import Theorems.hex_83.hex_51.Thm_GlobalTheory_PrimInv_intS_one
import Theorems.hex_a5.hex_40.Thm_GlobalTheory_PrimInv_intS_pow
import Theorems.hex_9d.hex_04.Thm_GlobalTheory_PrimInv_intS_single
import Theorems.hex_43.hex_bd.Thm_GlobalTheory_PrimInv_intS_sum
import Theorems.hex_fa.hex_65.Thm_GlobalTheory_PrimInv_intS_hsum
import Theorems.hex_17.hex_e8.Thm_GlobalTheory_PrimInv_latS_mul
import Theorems.hex_5a.hex_8f.Thm_GlobalTheory_PrimInv_latS_neg
import Theorems.hex_e3.hex_95.Thm_GlobalTheory_PrimInv_latS_sub
import Theorems.hex_56.hex_eb.Thm_GlobalTheory_PrimInv_latS_one
import Theorems.hex_00.hex_0a.Thm_GlobalTheory_PrimInv_latS_pow
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_PrimInv_latS_single
import Theorems.hex_07.hex_7f.Thm_GlobalTheory_PrimInv_latS_sum
import Theorems.hex_78.hex_6b.Thm_GlobalTheory_PrimInv_latS_hsum
import Theorems.hex_0e.hex_6f.Thm_GlobalTheory_PrimInv_divS_mul_int
import Theorems.hex_5e.hex_b6.Thm_GlobalTheory_PrimInv_divS_neg
import Theorems.hex_e4.hex_60.Thm_GlobalTheory_PrimInv_divS_pow
import Theorems.hex_0a.hex_49.Thm_GlobalTheory_PrimInv_pos_orderTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.PrimInv
theorem _root_.solution (A : ValuationSubring Ω) (c : Ω) (hnil : ∀ x ∈ A.nonunits, ∃ k : ℕ, ∃ z ∈ A, x ^ k = c * z)
    (L : ℕ) (hL : 0 < L) (P : HahnSeries ℚ Ω) (hP : Prim A P) (hPL : LatS L P) (n : ℕ) :
    ∃ Q : HahnSeries ℚ Ω, IntS A Q ∧ LatS L Q ∧ DivS A (c ^ n) (Q * P - 1) := by
  have hLq : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'

  set S : Set ℚ := {r | P.coeff r ≠ 0 ∧ (P.coeff r)⁻¹ ∈ A} with hSdef
  have hSne : S.Nonempty := by obtain ⟨r, h1, h2⟩ := hP.2; exact ⟨r, h1, h2⟩
  have hSwf : S.IsWF := P.isWF_support.mono (fun r hr => (HahnSeries.mem_support _ _).2 hr.1)
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0 ∈ S, ∀ r ∈ S, i0 ≤ r :=
    ⟨hSwf.min hSne, hSwf.min_mem hSne, fun r hr => hSwf.min_le hSne hr⟩
  obtain ⟨hu0, huinv⟩ := hi0
  set u := P.coeff i0 with hudef
  have huA : u ∈ A := hP.1 i0
  have hi0L : ∃ k : ℤ, -i0 * L = k := by
    obtain ⟨k, hk⟩ := hPL i0 hu0; exact ⟨-k, by rw [neg_mul, hk]; push_cast; ring⟩

  obtain ⟨P1, hP1e⟩ : ∃ P1 : HahnSeries ℚ Ω, P1 = HahnSeries.single (-i0) u⁻¹ * P := ⟨_, rfl⟩
  have hP1 : ∀ r, P1.coeff r = u⁻¹ * P.coeff (r + i0) := by
    intro r
    have := HahnSeries.coeff_single_mul_add (r := u⁻¹) (x := P) (a := r + i0) (b := -i0)
    rw [add_neg_cancel_right] at this
    rw [hP1e, this]
  have hP1I : IntS A P1 := by rw [hP1e]; exact intS_mul (intS_single huinv) hP.1
  have hP1L : LatS L P1 := by rw [hP1e]; exact latS_mul (latS_single hi0L) hPL

  obtain ⟨N, hN⟩ : ∃ N : HahnSeries ℚ Ω, ∀ r, N.coeff r = if r < 0 then P1.coeff r else 0 :=
    ⟨⟨fun r => if r < 0 then P1.coeff r else 0, P1.isPWO_support.mono (fun r hr => by
      simp only [Function.mem_support] at hr
      split_ifs at hr
      · exact (HahnSeries.mem_support _ _).2 hr
      · exact absurd rfl hr)⟩, fun r => rfl⟩
  have hNI : IntS A N := by
    intro r; rw [hN]; split_ifs
    · exact hP1I r
    · exact zero_mem A
  have hNL : LatS L N := by
    intro r hr; rw [hN] at hr; split_ifs at hr
    · exact hP1L r hr
    · exact absurd rfl hr
  have hNneg : ∀ r, N.coeff r ≠ 0 → r < 0 := by
    intro r hr; rw [hN] at hr; split_ifs at hr with h
    · exact h
    · exact absurd rfl hr
  have hNnon : ∀ r, N.coeff r ∈ A.nonunits := by
    intro r
    rw [hN]; split_ifs with h
    · rw [hP1, ValuationSubring.mem_nonunits_iff_or]
      by_cases hc : P.coeff (r + i0) = 0
      · left; rw [hc, mul_zero]
      · right
        intro hinv
        have : r + i0 ∈ S := by
          refine ⟨hc, ?_⟩
          have : (P.coeff (r + i0))⁻¹ = u⁻¹ * (u⁻¹ * P.coeff (r + i0))⁻¹ := by
            field_simp
          rw [this]; exact mul_mem huinv hinv
        have := hmin _ this
        linarith
    · rw [ValuationSubring.mem_nonunits_iff_or]; left; rfl

  have hF : N.support.Finite := by
    rcases N.support.eq_empty_or_nonempty with h | h
    · rw [h]; exact Set.finite_empty
    · refine ((Set.finite_Icc (⌊N.isWF_support.min h * L⌋) 0).image (fun k : ℤ => (k : ℚ) / L)).subset ?_
      intro r hr
      have hm := N.isWF_support.min_le h hr
      have hr' : N.coeff r ≠ 0 := (HahnSeries.mem_support _ _).1 hr
      have hrneg := hNneg r hr'
      obtain ⟨k, hk⟩ := hNL r hr'
      refine ⟨k, ⟨?_, ?_⟩, ?_⟩
      · have : ⌊N.isWF_support.min h * L⌋ ≤ ⌊r * L⌋ :=
          Int.floor_mono (mul_le_mul_of_nonneg_right hm (by positivity))
        rwa [hk, Int.floor_intCast] at this
      · have : (k : ℚ) ≤ 0 := by
          rw [← hk]; exact mul_nonpos_of_nonpos_of_nonneg hrneg.le (by positivity)
        exact_mod_cast this
      · show (k : ℚ) / L = r
        rw [← hk]; field_simp
  have hx : ∃ x ∈ A.nonunits, DivS A x N := by
    rcases hF.toFinset.eq_empty_or_nonempty with h | h
    · refine ⟨0, by rw [ValuationSubring.mem_nonunits_iff_or]; left; rfl, fun r => ⟨0, zero_mem A, ?_⟩⟩
      have : r ∉ N.support := by
        intro hr; have := (Set.Finite.mem_toFinset hF).2 hr; rw [h] at this; simp at this
      rw [HahnSeries.mem_support, not_not] at this
      rw [this, mul_zero]
    · obtain ⟨r0, hr0, hmax⟩ := Finset.exists_max_image _ (fun r => A.valuation (N.coeff r)) h
      refine ⟨N.coeff r0, hNnon r0, fun r => ?_⟩
      by_cases hr : N.coeff r = 0
      · exact ⟨0, zero_mem A, by rw [hr, mul_zero]⟩
      · have hr0' : N.coeff r0 ≠ 0 := (HahnSeries.mem_support _ _).1 ((Set.Finite.mem_toFinset hF).1 hr0)
        refine ⟨N.coeff r / N.coeff r0, ?_, by field_simp⟩
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
        have hle := hmax r ((Set.Finite.mem_toFinset hF).2 ((HahnSeries.mem_support _ _).2 hr))
        have hpos : 0 < A.valuation (N.coeff r0) := by
          rw [zero_lt_iff]; exact (map_ne_zero _).2 hr0'
        exact (div_le_one₀ hpos).2 hle
  obtain ⟨x, hxn, hxN⟩ := hx
  obtain ⟨k, z, hz, hxk⟩ := hnil x hxn

  obtain ⟨E, hEe⟩ : ∃ E : HahnSeries ℚ Ω, E = P1 - 1 - N := ⟨_, rfl⟩
  have hE0 : ∀ r ≤ 0, E.coeff r = 0 := by
    intro r hr
    rw [hEe, HahnSeries.coeff_sub, HahnSeries.coeff_sub, hN, HahnSeries.coeff_one]
    rcases hr.lt_or_eq with h | h
    · rw [if_pos h, if_neg h.ne]; ring
    · subst h
      rw [if_neg (lt_irrefl _), if_pos rfl, hP1, zero_add, inv_mul_cancel₀ hu0]; ring
  have hEpos : 0 < (-E).orderTop := pos_orderTop _ (fun r hr => by simp [hE0 r hr])
  have hEI : IntS A E := by rw [hEe]; exact intS_sub (intS_sub hP1I intS_one) hNI
  have hEL : LatS L E := by rw [hEe]; exact latS_sub (latS_sub hP1L latS_one) hNL
  obtain ⟨R, hRe⟩ : ∃ R : HahnSeries ℚ Ω, R = (HahnSeries.SummableFamily.powers (-E)).hsum := ⟨_, rfl⟩
  have hR : (1 + E) * R = 1 := by
    have := HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hEpos
    rwa [sub_neg_eq_add, ← hRe] at this
  have hRI : IntS A R := by rw [hRe]; exact intS_hsum hEpos (intS_neg hEI)
  have hRL : LatS L R := by rw [hRe]; exact latS_hsum hEpos (latS_neg hEL)
  obtain ⟨G, hGe⟩ : ∃ G : HahnSeries ℚ Ω, G = ∑ j ∈ Finset.range (k * n), (-(N * R)) ^ j := ⟨_, rfl⟩
  have hg : (1 - -(N * R)) * G = 1 - (-(N * R)) ^ (k * n) := by rw [hGe]; exact mul_neg_geom_sum _ _
  have hGI : IntS A G := by rw [hGe]; exact intS_sum (fun j => intS_pow (intS_neg (intS_mul hNI hRI)) j)
  have hGL : LatS L G := by rw [hGe]; exact latS_sum (fun j => latS_pow (latS_neg (latS_mul hNL hRL)) j)
  refine ⟨R * G * HahnSeries.single (-i0) u⁻¹, intS_mul (intS_mul hRI hGI) (intS_single huinv),
    latS_mul (latS_mul hRL hGL) (latS_single hi0L), ?_⟩
  have hQP : R * G * HahnSeries.single (-i0) u⁻¹ * P - 1 = -(-(N * R)) ^ (k * n) := by
    have hP1' : P1 = 1 + E + N := by rw [hEe]; ring
    calc R * G * HahnSeries.single (-i0) u⁻¹ * P - 1 = R * G * P1 - 1 := by rw [hP1e]; ring
      _ = -(-(N * R)) ^ (k * n) := by rw [hP1']; linear_combination G * hR + hg
  rw [hQP]
  have hD : DivS A (x ^ (k * n)) (-(-(N * R)) ^ (k * n)) :=
    divS_neg (divS_pow (divS_neg (divS_mul_int hxN hRI)) _)
  intro r
  obtain ⟨w, hw, e⟩ := hD r
  refine ⟨z ^ n * w, mul_mem (pow_mem hz n) hw, ?_⟩
  rw [e, pow_mul, hxk, mul_pow]; ring
end GlobalTheory.PrimInv
