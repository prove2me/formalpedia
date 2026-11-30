-- Prove2me | solution 1 for GlobalTheory.GelfCentral.gelfS_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:43.238014+00:00
-- url     : https://prove2.me/submissions/a843dd37-e292-48ac-b8ed-13062fb50c4f

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecialStatement
import Definitions.hex_a7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroupStatement
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegreeStatement
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansionStatement
import Definitions.hex_1c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension
import Theorems.hex_af.hex_e1.Thm_GlobalTheory_GelfCentral_ewordS_eval
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GelfCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.GelfCentral
theorem _root_.solution (ε : Fin n → Bool) (m : ℤ) (j : ℕ) (G : V ε m) {x : Matrix (Fin n) (Fin n) ℂ}
    (hx : inUJ ε x) : gelfS ε j G.1 x = (((∑ a : Fin (j + 1) → Fin n,
      ((cycWord a).map (fun p => T ε m p.1 p.2)).prod) G : V ε m) : _ → ℂ) x := by
  rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => ewordS_eval ε m _ G x hx
end GlobalTheory.GelfCentral
