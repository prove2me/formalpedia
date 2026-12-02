-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_primitive_bigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:42.09432+00:00
-- url     : https://prove2.me/submissions/3fdd205a-f194-4221-8aec-bf8b9e643687

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_5c.hex_27.Thm_UnitaryProducts_PaperProof_burgarth_primitive_uniform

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
theorem _root_.solution {H Hd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|)
    (τ : ℕ → ℝ) (hτ : ∀ T : ℕ, 0 < T → τ T ∈ Icc (0 : ℝ) T) :
    (fun T : ℕ ↦ ∫ u in (0 : ℝ)..τ T,
      H (u / T) - H ((⌊u + 1 / 2⌋ : ℝ) / T)) =O[atTop]
      (fun T : ℕ ↦ (1 : ℝ) / T) := by
  apply Asymptotics.IsBigO.of_bound (3 * L / 4 + unitSupNorm Hd / 2)
  filter_upwards [eventually_ge_atTop 1] with T hT
  have ht : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / T)]
  exact (burgarth_primitive_uniform ht hd hlip (τ T) (hτ T ht)).trans_eq (by ring)
end UnitaryProducts.PaperProof
