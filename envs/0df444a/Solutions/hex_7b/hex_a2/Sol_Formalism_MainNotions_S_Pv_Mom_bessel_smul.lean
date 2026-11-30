-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.bessel_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:59:00.83814+00:00
-- url     : https://prove2.me/submissions/0589dfd8-5cf0-47b1-9124-aa7793dbeefa

import Definitions.hex_be.hex_14.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomBf
import Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
import Definitions.hex_7f.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomInt2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.LowestKTypeMultiplicity
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
    {z : Fin (2 * r + k + 1) → ℂ} {ψ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → ℂ}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)} {B : H → Wp}
    (hB : IsBesselMapSm z ψ σ π B) (α : ℂ) : IsBesselMapSm z ψ σ π (fun v => α • B v) := by
  obtain ⟨h1, h2, h3, C, Ws, hWs, hbd⟩ := hB
  refine ⟨fun v hv w hw => ?_, fun a v hv => ?_, fun h hh m hm v hv => ?_, ‖α‖ * C, Ws, hWs, fun v hv => ?_⟩
  · show α • B (v + w) = α • B v + α • B w
    rw [h1 v hv w hw, smul_add]
  · show α • B (a • v) = a • (α • B v)
    rw [h2 a v hv, smul_comm]
  · show α • B (σ (h * m) v) = ψ m • π h (α • B v)
    rw [h3 h hh m hm v hv, map_smul, smul_comm]
  · show ‖α • B v‖ ≤ ‖α‖ * C * _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbd v hv) (norm_nonneg _)
end Formalism.MainNotions.S.Pv.Mom
