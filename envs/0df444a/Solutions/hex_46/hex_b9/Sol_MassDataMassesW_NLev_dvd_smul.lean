-- Prove2me | solution 1 for MassDataMassesW.NLev.dvd_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:56:48.870337+00:00
-- url     : https://prove2.me/submissions/9eaffd6c-44bc-45f2-bc50-beadffffc24d

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Theorems.hex_82.hex_2e.Thm_MassDataMassesW_NLev_natCast_int
import Theorems.hex_fa.hex_27.Thm_MassDataMassesW_NLev_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)
namespace MassDataMassesW.NLev
theorem _root_.solution {P : Submodule (IntAf I.F I.E) (VA I)} {c d : ℕ} (h : c ∣ d) {v : VA I}
    (hv : (c : I.E ⊗[I.F] Af I.F) • v ∈ P) : (d : I.E ⊗[I.F] Af I.F) • v ∈ P := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm, mul_smul]
  exact sm I (natCast_int I k) hv
end MassDataMassesW.NLev
