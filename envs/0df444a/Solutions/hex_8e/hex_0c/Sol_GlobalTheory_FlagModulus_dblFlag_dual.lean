-- Prove2me | solution 1 for GlobalTheory.FlagModulus.dblFlag_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:48.809891+00:00
-- url     : https://prove2.me/submissions/34f1a485-2fc5-4444-99db-7b9cf5e78a43

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_b1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConjStatement
import Definitions.hex_de.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitaryStatement
import Definitions.hex_5c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPartStatement
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProdStatement
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTransposeStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjGaugeMeasureEqInvDetSmulStatement
import Definitions.hex_06.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulus
import Theorems.hex_ae.hex_99.Thm_GlobalTheory_FlagModulus_form_symm
import Theorems.hex_58.hex_45.Thm_GlobalTheory_FlagModulus_mem_perpJ
import Theorems.hex_4d.hex_81.Thm_GlobalTheory_FlagModulus_dblFlag_sub
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_73.hex_72.Thm_GlobalTheory_T_signedFormOrthogonal_finrank_det_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
open Formalism.REAL (Jm inG UJ Jm_mul_self Jm_conjTranspose)
variable {n : ℕ} {ε : Fin n → Bool}
variable {a : ℕ}
variable {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.FlagModulus
theorem _root_.solution {s : ℕ} (hs : s ≤ 2 * a + 1) :
    dblFlag ε W (2 * a + 1 - s) = perpJ ε (dblFlag ε W s) := by
  by_cases h : s ≤ a
  · exact dblFlag_sub h
  · have ht : 2 * a + 1 - s ≤ a := by omega
    have e := dblFlag_sub (ε := ε) (W := W) ht
    rw [show 2 * a + 1 - (2 * a + 1 - s) = s by omega] at e
    rw [e]
    have h40 := GlobalTheory.T.signedFormOrthogonal_finrank_det_unitary n ε (dblFlag ε W (2 * a + 1 - s)) (perpJ ε (dblFlag ε W (2 * a + 1 - s)))
      (fun y => mem_perpJ)
    apply le_antisymm
    · intro x hx
      rw [mem_perpJ]
      intro y hy
      rw [mem_perpJ] at hy
      exact form_symm (hy x hx)
    · intro x hx
      rw [mem_perpJ] at hx
      exact h40.2.1 x hx
end GlobalTheory.FlagModulus
