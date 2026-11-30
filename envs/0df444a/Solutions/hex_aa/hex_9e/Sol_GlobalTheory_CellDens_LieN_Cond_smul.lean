-- Prove2me | solution 1 for GlobalTheory.CellDens.LieN.Cond.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:02:07.773491+00:00
-- url     : https://prove2.me/submissions/6bd7d948-0b08-4675-bd98-5f150c1849a5

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlag
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal Nat
noncomputable section
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.LieN
namespace GlobalTheory.CellDens.LieN
namespace Cond
theorem _root_.solution {k r : ℕ} {X : Mat k r} (h : Cond k r X) (t : ℝ) : Cond k r ((t : ℂ) • X) := by
  refine ⟨?_, fun i j hij => by rw [Matrix.smul_apply, h.2 i j hij, smul_zero]⟩
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ← smul_add, h.1,
    smul_zero]
end Cond
end GlobalTheory.CellDens.LieN
