-- Prove2me | solution 1 for GlobalTheory.KerRescale.tieR_un
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:00.575043+00:00
-- url     : https://prove2.me/submissions/87d47d09-e5fc-46ee-9886-e8c05b71ba15

import Mathlib
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_24.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdOfMemSupport
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Ker_unF_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerRescale
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G Formalism.L2.Ker Classical
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D) {Dx : DivX D} {Tw : TwForms D}
  (a : ∀ w : D.what₂.places.Pl, D.what₂.Word → D.what₂.Tup → D.what₂.Tau → Cw D w)
namespace GlobalTheory.KerRescale
theorem _root_.solution (ha : ∀ w u μ τ, ‖a w u μ τ‖ = 1) (hB : BasOk P O B) (hC : CanOnto P) (h : KerEntHyp P O B Dx Tw) (u : D.what₂.Word)
    (μ : D.what₂.Tup) (hR : GL3Columns.RhoAlg (O u μ)) (w : D.what₂.places.Pl) : (tieR P O B a ha hB hC h u μ w).UnIs := by
  intro i hi c c'
  show _ * unC P O B u μ w i c c' = _
  unfold unC
  rw [if_neg (unF_ne P O B hB u μ hR w i hi c c')]
  unfold GL3Columns.KFTie.un
  rw [mul_assoc]
  rfl
end GlobalTheory.KerRescale
