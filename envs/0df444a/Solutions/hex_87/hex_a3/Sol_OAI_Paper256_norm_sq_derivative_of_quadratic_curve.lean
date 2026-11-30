-- Prove2me | solution 1 for OAI.Paper256.norm_sq_derivative_of_quadratic_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T20:48:58.574698+00:00
-- url     : https://prove2.me/submissions/95eddf52-bf32-47be-b97e-a1127e7b5d36

-- Generated from openai/math@1581d4c lean/OAI/Analysis/HyperbolicCones/TangentLimit.lean:L14-L33
-- (upload_full_project.md Phase 4): solution for node OAI.Paper256.norm_sq_derivative_of_quadratic_curve. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_41.hex_a9.Def_HyperbolicCones
import Definitions.hex_62.hex_c7.Def_OAI_Analysis_HyperbolicCones_Model
import Definitions.hex_e1.hex_12.Def_OAI_Analysis_HyperbolicCones_MatrixBasic
import Definitions.hex_7c.hex_b8.Def_OAI_Analysis_HyperbolicCones_MatrixLinear
import Definitions.hex_34.hex_75.Def_OAI_Analysis_HyperbolicCones_PencilConjugation
import Definitions.hex_29.hex_4d.Def_OAI_Analysis_HyperbolicCones_PencilBlocks
import Definitions.hex_b3.hex_f5.Def_OAI_Analysis_HyperbolicCones_RawBlocks
import Definitions.hex_a2.hex_4b.Def_OAI_Analysis_HyperbolicCones_KernelSpectrum
import Definitions.hex_a8.hex_8b.Def_OAI_Analysis_HyperbolicCones_PencilTopology
import Definitions.hex_db.hex_eb.Def_OAI_Analysis_HyperbolicCones_SplitBasic
import Definitions.hex_67.hex_0d.Def_OAI_Analysis_HyperbolicCones_SplitFrame
import Definitions.hex_18.hex_53.Def_OAI_Analysis_HyperbolicCones_CongruenceMaps
import Definitions.hex_d6.hex_14.Def_OAI_Analysis_HyperbolicCones_BlockNormalization
import Definitions.hex_87.hex_0f.Def_OAI_Analysis_HyperbolicCones_BlockReduction
import Definitions.hex_a9.hex_34.Def_OAI_Analysis_HyperbolicCones_ScalingAlgebra
import Definitions.hex_cc.hex_fb.Def_OAI_Analysis_HyperbolicCones_FiniteTopology
import Definitions.hex_8e.hex_9d.Def_OAI_Analysis_HyperbolicCones_PencilLimit
import Definitions.hex_cb.hex_36.Def_OAI_Analysis_HyperbolicCones_Coordinates
import Definitions.hex_61.hex_0d.Def_OAI_Analysis_HyperbolicCones_ConeMatrix
import Definitions.hex_e0.hex_c2.Def_OAI_Analysis_HyperbolicCones_GramProjection
import Definitions.hex_e3.hex_1e.Def_OAI_Analysis_HyperbolicCones_KernelSmooth
import Definitions.hex_ff.hex_71.Def_OAI_Analysis_HyperbolicCones_TangentBasic

-- ---- from OAI.Analysis.HyperbolicCones.TangentLimit ----
namespace OAI

noncomputable section

open scoped Topology
open Filter

universe u

namespace Paper256

theorem norm_sq_derivative_of_quadratic_curve
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (v : F) (α β : ℝ) (hβ : 0 ≤ β)
    (hf : HasDerivAt f v 0) (hzero : f 0 = 0)
    (hval : ∀ s : ℝ, ‖f s‖ ^ 2 = s ^ 2 / (1 + s ^ 2 * β) * α) :
    ‖v‖ ^ 2 = α := by
  have ht : Tendsto (fun s : ℝ => ‖s⁻¹ • f s‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖v‖ ^ 2)) := by
    simpa only [zero_add, hzero, sub_zero] using hf.tendsto_slope_zero.norm.pow 2
  have hc : ContinuousAt (fun s : ℝ => α / (1 + s ^ 2 * β)) 0 := by
    fun_prop (disch := norm_num)
  have hr : Tendsto (fun s : ℝ => α / (1 + s ^ 2 * β)) (𝓝[≠] 0) (𝓝 α) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have he : (fun s : ℝ => ‖s⁻¹ • f s‖ ^ 2) =ᶠ[𝓝[≠] 0]
      (fun s : ℝ => α / (1 + s ^ 2 * β)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    have hd : 1 + s ^ 2 * β ≠ 0 := ne_of_gt (by positivity)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hval]
    field_simp
  exact tendsto_nhds_unique ht (hr.congr' he.symm)

end Paper256

end

end OAI

-- ---- platform node ----
open OAI OAI.Paper256
open scoped Topology
open Filter


theorem solution.{u} : type_of% @_root_.OAI.Paper256.norm_sq_derivative_of_quadratic_curve.{u} := @_root_.OAI.Paper256.norm_sq_derivative_of_quadratic_curve.{u}
