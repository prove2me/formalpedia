-- Prove2me | solution 1 for GlobalTheory.DSId.PermK.UJ_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:38:24.695617+00:00
-- url     : https://prove2.me/submissions/e4c22cac-fbd2-41cb-b0a7-a3effbf01b1a

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupStructuresPermConjInvariantStatement
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_DSId_PermK_comp_symm
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_Dec_FormF_UJ_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DSId GlobalTheory.DSId.PermK
open GlobalTheory.Dec.FormF
variable {n : ℕ}
namespace GlobalTheory.DSId.PermK
theorem _root_.solution {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) {g : Matrix (Fin n) (Fin n) ℂ} (h : g ∈ UJset (ε ∘ s)) :
    g.submatrix s.symm s.symm ∈ UJset ε := by
  have h' := GlobalTheory.Dec.FormF.UJ_perm s.symm h
  rwa [PermK.comp_symm] at h'
end GlobalTheory.DSId.PermK
