-- Prove2me | solution 1 for PI.EF.Rect.rect_residue_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:43:08.501337+00:00
-- url     : https://prove2.me/submissions/7aa516c1-0cdf-4d06-bf59-68f3fcf29ef0

import Mathlib
import Definitions.hex_2f.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectIntEqZeroOfDifferentiableOn
import Theorems.hex_96.hex_0a.Thm_PI_EF_Rect_ne_of_mem_bdry_of_mem_open
import Theorems.hex_73.hex_38.Thm_PI_EF_Rect_rectInt_congr
import Theorems.hex_1d.hex_b9.Thm_PI_EF_Rect_rectInt_add
import Theorems.hex_03.hex_1f.Thm_PI_EF_Rect_rectInt_const_mul
import Theorems.hex_9c.hex_30.Thm_PI_EF_Rect_rectInt_finset_sum
import Theorems.hex_14.hex_cc.Thm_PI_EF_Rect_rectBdry_subset
import Theorems.hex_c2.hex_da.Thm_PI_EF_Rect_le_of_mem_rectOpen
import Theorems.hex_05.hex_c2.Thm_PI_EF_Rect_continuousOn_div_sub
import Theorems.hex_0a.hex_37.Thm_PI_EF_Rect_continuousOn_div_sub_sq
import Theorems.hex_03.hex_f2.Thm_PI_EF_Rect_rectInt_div_sub
import Theorems.hex_87.hex_e8.Thm_PI_EF_Rect_rectInt_div_sub_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF PI.EF.Rect
open Complex MeasureTheory intervalIntegral Set Filter Topology Real
namespace PI.EF.Rect
theorem _root_.solution {z w : ℂ} {H E : ℂ → ℂ} (Z : Finset ℂ) (wt : ℂ → ℂ) (e : ℂ)
    (h0 : (0 : ℂ) ∈ rectOpen z w) (hH : DifferentiableOn ℂ H (rectClosed z w))
    (hE : DifferentiableOn ℂ E (rectClosed z w)) (hZ : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ∈ rectOpen z w) :
    rectInt (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + e / s) * (E s / s)) z w =
      2 * π * I * (H 0 * E 0 + (∑ ρ ∈ Z, wt ρ * ((E ρ - E 0) / ρ)) + e * deriv E 0) := by
  obtain ⟨hre, him⟩ := le_of_mem_rectOpen h0
  have hsub := rectBdry_subset hre him
  have hEb : ContinuousOn E (rectBdry z w) := hE.continuousOn.mono hsub
  have hA : ContinuousOn (fun s => H s * E s / (s - 0)) (rectBdry z w) :=
    continuousOn_div_sub h0 ((hH.mul hE).continuousOn.mono hsub)
  have hT : ∀ ρ ∈ Z, ContinuousOn
      (fun s => wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))) (rectBdry z w) :=
    fun ρ hρ => (continuousOn_const.mul (continuousOn_div_sub (hZ ρ hρ).2 hEb)).add
      (continuousOn_const.mul (continuousOn_div_sub h0 hEb))
  have hB : ContinuousOn
      (fun s => ∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))))
      (rectBdry z w) := continuousOn_finsetSum _ hT
  have hC : ContinuousOn (fun s => e * (E s / (s - 0) ^ 2)) (rectBdry z w) :=
    continuousOn_const.mul (continuousOn_div_sub_sq h0 hEb)
  have hcong : EqOn (fun s => (H s + (∑ ρ ∈ Z, wt ρ / (s - ρ)) + e / s) * (E s / s))
      (fun s => H s * E s / (s - 0) +
        (∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0)))) +
        e * (E s / (s - 0) ^ 2)) (rectBdry z w) := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_mem_bdry_of_mem_open hs h0
    simp only [sub_zero]
    rw [add_mul, add_mul, Finset.sum_mul]
    have hterm : ∀ ρ ∈ Z, wt ρ / (s - ρ) * (E s / s) =
        wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / s) := by
      intro ρ hρ
      have hρ0 := (hZ ρ hρ).1
      have hsρ : s - ρ ≠ 0 := sub_ne_zero.2 (ne_of_mem_bdry_of_mem_open hs (hZ ρ hρ).2)
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm]
    congr 1
    · rw [mul_div_assoc]
    · rw [div_mul_div_comm, ← sq, mul_div_assoc]
  have hsum : ∀ ρ ∈ Z, rectInt (fun s => wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))) z w =
      2 * π * I * (wt ρ * ((E ρ - E 0) / ρ)) := by
    intro ρ hρ
    rw [rectInt_add (f := fun s => wt ρ / ρ * (E s / (s - ρ))) (g := fun s => -(wt ρ / ρ) * (E s / (s - 0)))
      (continuousOn_const.mul (continuousOn_div_sub (hZ ρ hρ).2 hEb))
      (continuousOn_const.mul (continuousOn_div_sub h0 hEb)), rectInt_const_mul, rectInt_const_mul,
      rectInt_div_sub (hZ ρ hρ).2 hE, rectInt_div_sub h0 hE]
    ring
  rw [rectInt_congr hcong,
    rectInt_add (f := fun s => H s * E s / (s - 0) +
        ∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0))))
      (g := fun s => e * (E s / (s - 0) ^ 2)) (hA.add hB) hC,
    rectInt_add (f := fun s => H s * E s / (s - 0))
      (g := fun s => ∑ ρ ∈ Z, (wt ρ / ρ * (E s / (s - ρ)) + -(wt ρ / ρ) * (E s / (s - 0)))) hA hB, rectInt_finset_sum Z _ hT,
    rectInt_div_sub (h := fun s => H s * E s) h0 (hH.mul hE), rectInt_const_mul, rectInt_div_sub_sq h0 hE,
    Finset.sum_congr rfl hsum, ← Finset.mul_sum]
  ring
end PI.EF.Rect
