-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.ht_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:23:29.711566+00:00
-- url     : https://prove2.me/submissions/a8767d40-1758-412f-ba45-c4d279fdcc58

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Theorems.hex_f7.hex_81.Thm_PositivityTheory_KB_HeightDistance_ht_mul_le
import Theorems.hex_67.hex_34.Thm_PositivityTheory_KB_HeightDistance_ht_pos
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem continuous_dist1_mul_dist1_tp_inv :
    Continuous (fun g : Gp L N => dist1 (fun w => ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
      dist1 (tp g⁻¹)) := by
  unfold dist1 tp
  simp only [Matrix.transpose_apply, Pi.inv_apply]
  fun_prop
end PositivityTheory.KB.HeightDistance
end
end

set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (hN : 1 ≤ N) (K : Set (Gp L N)) (hK : IsCompact K) :
    ∃ C, ∀ g ∈ K, ∀ x, ht (x * g) ≤ C * ht x := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_dist1_mul_dist1_tp_inv (L := L) (N := N)).continuousOn
  refine ⟨C, fun g hg x => ?_⟩
  have hEg := hC ⟨g, hg, rfl⟩
  exact (ht_mul_le hN x g).trans (mul_le_mul_of_nonneg_right hEg (ht_pos hN x).le)
end PositivityTheory.KB.HeightDistance
