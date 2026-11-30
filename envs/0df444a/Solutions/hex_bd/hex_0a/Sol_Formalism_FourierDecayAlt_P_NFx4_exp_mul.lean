-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.exp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:11.408745+00:00
-- url     : https://prove2.me/submissions/802fbc2e-ff37-4b4f-8dc3-712ead2adba5

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_70.hex_0b.Thm_Formalism_FourierDecayAlt_P_NFx4_wd_append
import Theorems.hex_21.hex_f4.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_wd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hD : IsOpen D) (hU : IsOpen U) {T S : Module.End ℂ (VS k r i D E)} (hT : Exp z z' hD U T)
    (hS : Exp z z' hD U S) : Exp z z' hD U (T * S) := by
  obtain ⟨ι, _, w, Tw, h⟩ := hT
  obtain ⟨ι', _, w', Sw, h'⟩ := hS
  refine ⟨ι × ι', inferInstance, fun p => w p.1 ++ w' p.2, fun p => Tw p.1 * Sw p.2, fun f hf => ?_⟩
  rw [mul_assoc, h' f hf, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h _ (contDiffOn_wd hU hf _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [wd_append, mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4
