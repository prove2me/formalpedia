-- Prove2me | solution 1 for GlobalTheory.DSSU.Local.mul_exp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:33:36.950444+00:00
-- url     : https://prove2.me/submissions/fcdf93e5-41d5-445e-9c21-749485f98946

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_28.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroup
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Local
variable {n : ℕ}
namespace GlobalTheory.DSSU.Local
theorem _root_.solution (ε : Fin n → Bool) {X g : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (h0 : X.trace = 0)
    (hg : g ∈ SUset ε) (t : ℝ) : g * NormedSpace.exp ((t : ℂ) • X) ∈ SUset ε := by
  refine ⟨indefinite_unitary_mul_mem ε hg.1 (exp_indefinite_unitary_holds n ε X hX t), ?_⟩
  rw [Matrix.det_mul, hg.2, GlobalTheory.SUVol.det_exp, Matrix.trace_smul, h0, smul_zero, Complex.exp_zero, one_mul]
end GlobalTheory.DSSU.Local
