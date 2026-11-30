-- Prove2me | solution 1 for ALCS.norm_Phi_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:41.548682+00:00
-- url     : https://prove2.me/submissions/30761785-8d91-4774-908f-993424dd236b

module
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Theorems.hex_da.hex_53.Thm_ALCS_delay
public import Theorems.hex_d5.hex_da.Thm_ALCS_exists_delay


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
namespace ALCS
theorem _root_.solution {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ‖S.Φ s‖ ≤ ‖S.Φ t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  obtain ⟨w, hw, hcat⟩ := exists_delay (t - s) u
  have heq := S.delay (t - s) s (sub_nonneg.2 hst) hs u w hcat
  rw [sub_add_cancel] at heq
  calc
    ‖S.Φ s u‖ = ‖S.Φ t w‖ := congrArg norm heq.symm
    _ ≤ ‖S.Φ t‖ * ‖w‖ := (S.Φ t).le_opNorm w
    _ ≤ ‖S.Φ t‖ * ‖u‖ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
end ALCS
