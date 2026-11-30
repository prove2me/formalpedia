-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.djU_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:45:42.968476+00:00
-- url     : https://prove2.me/submissions/c2e04b57-57b6-4f1a-8bad-c35d3ce5a9d2

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Theorems.hex_6f.hex_16.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_eta
import Theorems.hex_48.hex_31.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_eta
import Theorems.hex_c3.hex_74.Thm_Formalism_FourierDecayAlt_P_Ux3_hat_z_of_block3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (g : B.Mat k (j + ρ)) : DjU k j ρ g = (G.wMat j * bk31 g).det := by
  have h := hat_z_of_block3 (bk11 g) (g.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inl a))) (fun b => eB k j ρ (Sum.inl (Sum.inr b))))
    (g.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inl a))) (fun b => eB k j ρ (Sum.inr b))) (bk21 g) (bk22 g)
    (g.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inr a))) (fun b => eB k j ρ (Sum.inr b))) (bk31 g) (bk32 g) (bk33 g)
  have e : g = blk3 (bk11 g) (g.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inl a))) (fun b => eB k j ρ (Sum.inl (Sum.inr b))))
      (g.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inl a))) (fun b => eB k j ρ (Sum.inr b))) (bk21 g) (bk22 g)
      (g.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inr a))) (fun b => eB k j ρ (Sum.inr b))) (bk31 g) (bk32 g)
      (bk33 g) := block3_eta g
  unfold DjU
  conv_lhs => rw [e]
  rw [h]
end Formalism.FourierDecayAlt.P.PBI
