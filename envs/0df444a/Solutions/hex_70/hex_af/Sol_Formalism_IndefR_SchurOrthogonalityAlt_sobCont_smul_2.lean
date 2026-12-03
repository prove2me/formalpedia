-- Prove2me | solution 2 for Formalism.IndefR.SchurOrthogonalityAlt.sobCont_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:29:11.781166+00:00
-- url     : https://prove2.me/submissions/04c658b3-7d58-400a-ba5f-3337f0e81139

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_12.hex_77.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sum_map_norm_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {ℓ : H →ₗ[ℂ] ℂ} (c : ℂ) (h : Sobolev₂ Lie σ ℓ) : Sobolev₂ Lie σ (c • ℓ) := by
  obtain ⟨S, C, hS, hb⟩ := h
  refine ⟨S, ‖c‖ * |C|, hS, fun w hw => ?_⟩
  have e := hb w hw
  have a₀ := sum_map_norm_nonneg (σ := σ) S w
  rw [LinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_right (le_abs_self C) a₀)) (norm_nonneg c)
end Formalism.IndefR.SchurOrthogonalityAlt
