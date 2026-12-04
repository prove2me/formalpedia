-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.foldT_congr_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:05.145516+00:00
-- url     : https://prove2.me/submissions/3c9bcabf-0d8e-474e-82e6-28c7822268da

import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_9d.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegLiftOfParts
import Definitions.hex_4c.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightAverageSmoothComm
import Theorems.hex_bf.hex_d9.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_EH_apply
import Theorems.hex_de.hex_42.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_Xa_unit
import Theorems.hex_6e.hex_7a.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_Xb_unit
import Theorems.hex_64.hex_8e.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_rdV_congr
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_6f.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx8_rdV_congr
import Theorems.hex_04.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_top_apply__d377369294b5
import Theorems.hex_46.hex_8c.Thm_QmCapCommW_rdV_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {U : Set (Mat k r)} (hU : IsOpen U) :
    ∀ (ts : List (ℂ × Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) {f₁ f₂ : Mat k r → E},
      (∀ x ∈ U, x ∈ GV k r → f₁ x = f₂ x) →
      ∀ x ∈ U, x ∈ GV k r → Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.foldT ts f₁ x = Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.foldT ts f₂ x
  | [], _, _, h => h
  | t :: ts, f₁, f₂, h => by
    intro x hx hxG
    have ih := solution hU ts h
    show Top (Q.EH k r) t.1 t.2.1 t.2.2 (Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.foldT ts f₁) x =
      Top (Q.EH k r) t.1 t.2.1 t.2.2 (Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.foldT ts f₂) x
    rw [Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.top_apply', Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.top_apply', Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.EH_apply,
      Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.EH_apply, ih x hx hxG,
      Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.rdV_congr hU hx hxG (Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.Xa_unit _ _).1 ih,
      Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.rdV_congr hU hx hxG (Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.Xb_unit _ _).1 ih]
end Formalism.FourierDecayAlt.P.PBG
