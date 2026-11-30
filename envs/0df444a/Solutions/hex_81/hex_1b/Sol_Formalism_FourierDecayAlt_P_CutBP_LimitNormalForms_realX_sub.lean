-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.realX_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:13:54.419721+00:00
-- url     : https://prove2.me/submissions/9d161e9d-98c1-44a7-8cfc-e7a7fe88f6d4

import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Theorems.hex_bc.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_add
import Theorems.hex_16.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
variable {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} {L : R.LevelData (MA.A P (MA.DQ P)) P.r} {o κ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution {X Y : MA.A P (MA.DQ P)} (hX : RealX P Bs e L o κ X) (hY : RealX P Bs e L o κ Y) :
    RealX P Bs e L o κ (X - Y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y]
  exact realX_add hX (realX_smul _ hY)
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
