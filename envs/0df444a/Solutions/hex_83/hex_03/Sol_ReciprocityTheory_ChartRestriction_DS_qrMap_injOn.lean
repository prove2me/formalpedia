-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrMap_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:08:58.235444+00:00
-- url     : https://prove2.me/submissions/8b5a220e-06c9-4759-a3d7-f8eba66a09ef

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Theorems.hex_bf.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_unitary
import Theorems.hex_fe.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_det_ne
import Theorems.hex_14.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_cancel
import Theorems.hex_8f.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_tri_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : Set.InjOn (qrMap (N := N)) (Set.univ ×ˢ triPos N) := by
  rintro ⟨k, t⟩ ⟨-, ht⟩ ⟨k', t'⟩ ⟨-, ht'⟩ h
  have h' : toM k * upMat t = toM k' * upMat t' := h
  have e1 : (toM k')ᴴ * toM k * upMat t = upMat t' := by
    rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, qrA_unitary, Matrix.one_mul]
  have e2 : ((toM k')ᴴ * toM k)ᴴ * upMat t' = upMat t := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← h',
      ← Matrix.mul_assoc, qrA_unitary, Matrix.one_mul]
  have htt : t = t' := qrA_tri_unique ht ht' rfl rfl e1 e2
  subst htt
  have hk : toM k = toM k' := qrA_upMat_cancel (qrA_upMat_det_ne t ht) h'
  have hk' : k = k' := Subtype.ext (Units.ext hk)
  rw [hk']
end ReciprocityTheory.ChartRestriction.DS
