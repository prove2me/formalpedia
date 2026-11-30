-- Prove2me | solution 1 for GlobalTheory.Tube.closed_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:55:26.735284+00:00
-- url     : https://prove2.me/submissions/23729880-2b6d-4311-8fd6-c5f2142f6c0e

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_GramExp_isMatGroup_UH
import Theorems.hex_dd.hex_2d.Thm_GlobalTheory_Tube_Hd_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (hη : η = 1 ∨ η = -1) : IsClosed {g : PI.MtM (k + 1) | Matrix.of g ∈ UH (Hd k η)} :=
  (GlobalTheory.GramExp.isMatGroup_UH _ (Hd_sq k hη)).1
end GlobalTheory.Tube
