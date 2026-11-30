-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.continuousOn_dOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:40.305364+00:00
-- url     : https://prove2.me/submissions/45ae0f9f-c8a8-42f7-afd6-d86e6b731c0e

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_Count_Cartan_dOp_eq
import Theorems.hex_7e.hex_d5.Thm_GlobalTheory_Count_Cartan_norm_pos_of_isUnit
import Theorems.hex_cf.hex_10.Thm_Formalism_REAL_indefinite_unitary_preserves_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution (ε : Fin n → Bool) : ContinuousOn (dOp (n := n)) {g | inUJ ε g} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ g : Matrix (Fin 0) (Fin 0) ℂ, dOp g = dOp (0 : Matrix (Fin 0) (Fin 0) ℂ) :=
      fun g => by rw [Subsingleton.elim g 0]
    exact continuousOn_const.congr fun g _ => h0 g
  · have hc : ContinuousOn (fun g : Matrix (Fin n) (Fin n) ℂ => Real.log ‖g‖) {g | inUJ ε g} :=
      continuous_norm.continuousOn.log fun g hg => (norm_pos_of_isUnit hn (indefinite_unitary_preserves_form hg).2).ne'
    exact hc.congr fun g _ => dOp_eq g
end GlobalTheory.Count.Cartan
