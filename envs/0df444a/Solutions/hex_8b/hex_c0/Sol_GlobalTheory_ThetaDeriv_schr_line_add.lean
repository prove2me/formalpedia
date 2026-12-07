-- Prove2me | solution 1 for GlobalTheory.ThetaDeriv.schr_line_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:55:48.945325+00:00
-- url     : https://prove2.me/submissions/08add369-403b-4555-9376-75d37a4721e7

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpaceStatement
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticFormRealOneParamLineEqZeroStatement
import Definitions.hex_30.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtSchrodingerLinePureTensorZeroStatement
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergOperatorThetaTransformRealLi
import Theorems.hex_5f.hex_de.Thm_GlobalTheory_T_adelicSymplecticForm_realOneParamLine_eq_zero
import Theorems.hex_3c.hex_3e.Thm_GlobalTheory_ThetaTransform_schr_schr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaDeriv
variable {F : Type} [Field F] [NumberField F] {N : ℕ} [Invertible (2 : AF F)]
namespace GlobalTheory.ThetaDeriv
theorem _root_.solution (hF : IsTotallyReal F) (ψ : AddChar (AF F) ℂ) {M : ℝ →+ VA F N} (hM : IsRealLine M)
    (t h : ℝ) (Φ : (Fin N → AF F) → ℂ) :
    GlobalTheory.WeilM.schr ψ (M (t + h)) Φ = GlobalTheory.WeilM.schr ψ (M t) (GlobalTheory.WeilM.schr ψ (M h) Φ) := by
  rw [schr_schr, GlobalTheory.T.adelicSymplecticForm_realOneParamLine_eq_zero F N hF M hM t h, mul_zero, AddChar.map_zero_eq_one, one_smul, map_add]
end GlobalTheory.ThetaDeriv
