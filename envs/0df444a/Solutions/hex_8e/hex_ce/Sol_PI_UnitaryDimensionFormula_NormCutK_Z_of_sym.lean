-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.Z_of_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:28.989349+00:00
-- url     : https://prove2.me/submissions/43034b46-360e-4666-9137-817af51105b5

import Mathlib
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Theorems.hex_08.hex_63.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Z_sig
import Theorems.hex_58.hex_c1.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_symm
import Theorems.hex_8d.hex_40.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_sigA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence Matrix
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution {u w : VA X.B.I} {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (h : ZMod' X.B.I X.B.g (hA X.B.I w u - sigA X.B.I c)) : ZMod' X.B.I X.B.g (hA X.B.I u w - c) := by
  have e : hA X.B.I u w - c = sigA X.B.I (hA X.B.I w u - sigA X.B.I c) := by
    rw [map_sub, sigA_sigA, hA_symm X.B.I w u]
  rw [e]
  exact Z_sig X.B.I X.B.g h
end PI.UnitaryDimensionFormula.NormCutK
