-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_rounded_integral_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:23.243704+00:00
-- url     : https://prove2.me/submissions/6aaa85f4-e216-4ae7-a791-65d92794adea

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_a5.hex_0f.Thm_UnitaryProducts_PaperProof_burgarth_generator_integrals
public import Theorems.hex_7e.hex_2f.Thm_UnitaryProducts_Paper_rounded_hamiltonian_error_chain
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → 𝕄} {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    |(∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) -
      (T : ℝ) * ∫ s in (0 : ℝ)..1, ‖H s‖| ≤ D / 2 := by
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := fun _ hs ↦ (hd _ hs).continuousWithinAt
  have hKc : ContinuousOn (fun t ↦ H (t / T)) (Icc (0 : ℝ) T) :=
    hc.comp (continuous_id.div_const (T : ℝ)).continuousOn
      (fun _ ht ↦ ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩)
  have hKi := ((Prose.regulated_of_continuousOn hKc).intervalIntegrable_on hTr.le).norm
  have hGi := ((rounded_hamiltonian_regulated H T).intervalIntegrable_on hTr.le).norm
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖ - ‖H (t / T)‖)
    (a := (0 : ℝ)) (b := (T : ℝ)) (C := D / (2 * T)) (by
      intro t ht
      rw [uIoc_of_le hTr.le] at ht
      rw [Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans
        ((rounded_hamiltonian_error_chain hd hD (Ioc_subset_Icc_self ht)).1.trans
          (rounded_hamiltonian_error_chain hd hD (Ioc_subset_Icc_self ht)).2))
  rw [intervalIntegral.integral_sub hGi hKi, Real.norm_eq_abs,
    (burgarth_generator_integrals hc hT).1, sub_zero, abs_of_pos hTr] at hb
  exact hb.trans_eq (by field_simp)
end UnitaryProducts.PaperProof
