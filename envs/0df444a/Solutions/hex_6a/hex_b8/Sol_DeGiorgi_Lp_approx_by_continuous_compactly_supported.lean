-- Prove2me | solution 1 for DeGiorgi.Lp_approx_by_continuous_compactly_supported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:47:28.566456+00:00
-- url     : https://prove2.me/submissions/a9bd5b4a-236b-4083-9c53-466dee1f3305

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p volume)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (f - g) p volume < δ := by
  obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < δ := by
    by_cases hδ_top : δ = ⊤
    · exact ⟨1, one_pos, hδ_top ▸ ENNReal.ofReal_lt_top⟩
    · have hδ_lt_top : δ < ⊤ := lt_top_iff_ne_top.mpr hδ_top
      refine ⟨(δ / 2).toReal,
        ENNReal.toReal_pos (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
          (ENNReal.div_lt_top hδ_lt_top.ne (by norm_num)).ne, ?_⟩
      calc
        ENNReal.ofReal (δ / 2).toReal = δ / 2 :=
          ENNReal.ofReal_toReal (ENNReal.div_lt_top hδ_lt_top.ne (by norm_num)).ne
        _ < δ := ENNReal.half_lt_self hδ.ne' hδ_top
  obtain ⟨g, hg_supp, hg_smooth, hg_norm⟩ := hf.exist_eLpNorm_sub_le hp' hp hε_pos
  exact ⟨g, hg_smooth.continuous, hg_supp, lt_of_le_of_lt hg_norm hε_lt⟩
end DeGiorgi
