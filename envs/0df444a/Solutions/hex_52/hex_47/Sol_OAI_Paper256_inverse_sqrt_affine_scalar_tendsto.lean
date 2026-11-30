-- Prove2me | solution 1 for OAI.Paper256.inverse_sqrt_affine_scalar_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:00:27.826306+00:00
-- url     : https://prove2.me/submissions/a4dbcc65-ca2c-442e-bba9-1f7350e7665a

-- Generated from openai/math@1581d4c lean/OAI/Analysis/HyperbolicCones/SpectralContinuity.lean:L35-L48
-- (upload_full_project.md Phase 4): solution for node OAI.Paper256.inverse_sqrt_affine_scalar_tendsto. The node keeps its source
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

-- ---- from OAI.Analysis.HyperbolicCones.SpectralContinuity ----
namespace OAI

/-! Finite spectral convergence, including eigenvalues equal to zero. -/

noncomputable section
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix Filter Topology
universe u

namespace Paper256

theorem inverse_sqrt_affine_scalar_tendsto (μ : ℝ) (hμ : 0 ≤ μ) :
    Tendsto (fun t : ℝ => (Real.sqrt (1 + (t - 1) * μ))⁻¹) atTop
      (𝓝 (if μ = 0 then 1 else 0)) := by
  by_cases hzero : μ = 0
  · simp [hzero]
  · have hpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hzero)
    have haff : Tendsto (fun t : ℝ => 1 + (t - 1) * μ) atTop atTop := by
      have hm := (tendsto_id.const_mul_atTop hpos).atTop_add
        (tendsto_const_nhds (x := 1 - μ))
      convert hm using 1
      ext t
      simp only [id_eq]
      ring
    simpa [hzero, Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp haff)

end Paper256

end

end OAI

-- ---- platform node ----
open OAI OAI.Paper256
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix Filter Topology


theorem solution : type_of% @_root_.OAI.Paper256.inverse_sqrt_affine_scalar_tendsto := @_root_.OAI.Paper256.inverse_sqrt_affine_scalar_tendsto
