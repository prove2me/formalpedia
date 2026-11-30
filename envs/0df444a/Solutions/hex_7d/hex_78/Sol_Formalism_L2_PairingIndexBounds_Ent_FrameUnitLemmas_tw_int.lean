-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.tw_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:18.98379+00:00
-- url     : https://prove2.me/submissions/1f24aeb3-c25e-4115-973a-0d45aff3fbe4

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Theorems.hex_bf.hex_e8.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_sig_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (Oc : Subring Kc)
namespace Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
theorem _root_.solution (hO : ∀ o : X.G.O, algebraMap X.G.Kf Kc (algebraMap X.G.O X.G.Kf o) ∈ Oc) (b : BX X) (x : X.G.P.W b.1) :
    algebraMap X.G.Kf Kc (X.G.P.ι b.1 ((X.G.P.σ b.1 ^ b.2.val) (algebraMap (X.G.P.W b.1) (X.G.P.Qq b.1) x))) ∈ Oc := by
  obtain ⟨y, hy⟩ := sig_int X b.1 b.2.val x
  rw [hy, (X.G.P.setting b.1).ι_comp]
  exact hO _
end Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
