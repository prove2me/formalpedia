-- Prove2me | solution 1 for Formalism.L2.Ker.unF_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:04:34.367084+00:00
-- url     : https://prove2.me/submissions/cb87cb9d-378a-4b50-8909-b4e6a6e8c53d

import Mathlib
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Theorems.hex_7e.hex_ad.Thm_Formalism_L2_Ker_lamC_ne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)
variable {Dx : DivX D} {Tw : TwForms D}
namespace Formalism.L2.Ker
theorem _root_.solution (hB : BasOk P O B) (u : D.what₂.Word) (μ : D.what₂.Tup) (hR : GL3Columns.RhoAlg (O u μ)) (w : D.what₂.places.Pl) (i : ℕ) (hi : i < D.R.m)
    (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) : unF P O B u μ w i c c' ≠ 0 := by
  unfold unF
  refine mul_ne_zero (mul_ne_zero (lamC_ne _ ((hR i hi).1 c) (Units.ne_zero _)) ?_) (mul_ne_zero (lamC_ne _ ((hR i hi).2 c') (Units.ne_zero _)) ?_)
  · exact Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (hB u μ w i hi.le c τ).1
  · exact Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (hB u μ w (i + 1) hi c' τ).1
end Formalism.L2.Ker
