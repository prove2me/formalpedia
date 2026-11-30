-- Prove2me | solution 1 for GlobalTheory.DSSU.Local.matrix_unit_action_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:20:16.087344+00:00
-- url     : https://prove2.me/submissions/86783e01-fbfb-40fb-917f-40cdb5896ef6

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_28.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroup
import Theorems.hex_d9.hex_7c.Thm_GlobalTheory_DSSU_Local_trace_traceFreeMatrixUnit_eq_zero
import Theorems.hex_d2.hex_6f.Thm_GlobalTheory_DSSU_Local_trace_cpart1
import Theorems.hex_61.hex_54.Thm_GlobalTheory_DSSU_Local_trace_cpart2
import Theorems.hex_2c.hex_15.Thm_GlobalTheory_DSSU_Local_rd_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds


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
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (G₁ G₂ : Matrix (Fin n) (Fin n) ℂ → ℂ) (a b : Fin n),
    (∀ g ∈ SUset ε, G₁ g = G₂ g) → ∀ g ∈ SUset ε, Ec ε (E0 a b) G₁ g = Ec ε (E0 a b) G₂ g := by
  intro n ε G₁ G₂ a b h g hg
  obtain ⟨h1, h2, -⟩ := complex_parts_mem_lie_algebra_holds n ε (E0 a b)
  unfold Ec
  rw [rd_congr ε h1 (trace_cpart1 ε _ (trace_traceFreeMatrixUnit_eq_zero a b)) h hg, rd_congr ε h2 (trace_cpart2 ε _ (trace_traceFreeMatrixUnit_eq_zero a b)) h hg]
end GlobalTheory.DSSU.Local
