-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.contDiffOn_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:47:35.475072+00:00
-- url     : https://prove2.me/submissions/46ca1c5a-edc6-456e-a866-cd30a8320b3d

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_99.hex_31.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiff_entry
import Theorems.hex_1d.hex_8f.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_contDiffOn_invRoot
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Chol
variable {n m k : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Chol
theorem _root_.solution (i : Fin n) :
    ContDiffOn ℝ ∞ (fun P : Mat (n + 1) => col P i) {P | P.PosDef} :=
  (contDiff_entry i.succ 0).contDiffOn.mul contDiffOn_invRoot
end GlobalTheory.CompanionTheory.ConeHaar.Chol
