-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.controlledImage_error_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:38.914621+00:00
-- url     : https://prove2.me/submissions/23dd9dde-f5ee-47f8-8117-ce8025fbc1f2

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_54.hex_85.Thm_CVQKD_VirtualSymmetry_discarded_undoClassicalFlag_error_le

noncomputable section

section
/-! A finite-input positive trace-preserving map followed by the literal
controlled honest-record change and flag discard. Every norm bound is derived
from positivity and trace preservation in the actual trace norm. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Positivity and trace preservation imply the required actual trace-norm
contraction on every Hermitian input, with no separate norm hypothesis. -/
private theorem positiveTP_norm_le
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T) (T : FiniteReference (I := I)) :
    ‖Φ T‖ ≤ ‖T‖ := by
  have h := positiveMap_norm_le Φ.toLinearMap hΦ zero_le_one (by
    intro S hS
    change realTrace (Φ S) ≤ 1 * realTrace S
    rw [ht S hS, one_mul]) T
  simpa only [coe_coe, one_mul] using h

private theorem positiveTP_norm_sub_le
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    (T S : FiniteReference (I := I)) : ‖Φ T - Φ S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact positiveTP_norm_le Φ hΦ ht (T - S)
end CVQKD.VirtualSymmetry
end

/-! A finite-input positive trace-preserving map followed by the literal
controlled honest-record change and flag discard. Every norm bound is derived
from positivity and trace preservation in the actual trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {f g : Outcome n × Outcome n → FiniteReference (I := I)}
    (hf : Integrable f (volume.prod volume)) (hg : Integrable g (volume.prod volume)) :
    (∫ z, ‖controlledImage n U Φ f z - controlledImage n U Φ g z‖ ∂volume.prod volume) ≤
      ∫ z, ‖f z - g z‖ ∂volume.prod volume := by
  have h := discarded_undoClassicalFlag_error_le n U (fun z => Φ (f z)) (fun z => Φ (g z))
    (Φ.integrable_comp hf).aestronglyMeasurable (Φ.integrable_comp hg).aestronglyMeasurable
    ((Φ.integrable_comp hf).sub (Φ.integrable_comp hg)).norm
    (Filter.Eventually.of_forall fun z => hc (f z)) (Filter.Eventually.of_forall fun z => hc (g z))
  apply h.trans
  exact integral_mono ((Φ.integrable_comp hf).sub (Φ.integrable_comp hg)).norm
    (hf.sub hg).norm (fun z => positiveTP_norm_sub_le Φ hΦ ht (f z) (g z))
