-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_primitive_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:34:36.976237+00:00
-- url     : https://prove2.me/submissions/e9a4ad90-fd17-48ee-babf-da487fde0cb8

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_2c.hex_2c.Thm_UnitaryProducts_PaperProof_burgarth_primitive_bound
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le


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
theorem _root_.solution {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖∫ u in (0 : ℝ)..t, H (u / T) - H ((⌊u + 1 / 2⌋ : ℝ) / T)‖ ≤
        (3 * L / 4 + unitSupNorm Hd / 2) / T := by
  have hdc : ContinuousOn Hd (Icc (0 : ℝ) 1) := continuousOn_of_norm_sub_le hlip
  exact fun _ ht ↦ burgarth_primitive_bound hT hd (fun _ hs ↦ norm_le_unitSupNorm hdc hs) hlip ht
end UnitaryProducts.PaperProof
