-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.locS_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:46:15.765276+00:00
-- url     : https://prove2.me/submissions/c676eb49-3554-462e-849d-186188b34507

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Theorems.hex_de.hex_83.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_locS_mono
import Theorems.hex_17.hex_40.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_locS_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt IsDedekindDomain
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (S : Submonoid R) {L M : Submodule R W} (h1 : L ≤ Formalism.HermitianLatticesTheory.locS S M)
    (h2 : M ≤ Formalism.HermitianLatticesTheory.locS S L) : Formalism.HermitianLatticesTheory.locS S L = Formalism.HermitianLatticesTheory.locS S M := by
  apply le_antisymm
  · calc Formalism.HermitianLatticesTheory.locS S L ≤ Formalism.HermitianLatticesTheory.locS S (Formalism.HermitianLatticesTheory.locS S M) := locS_mono S h1
      _ = Formalism.HermitianLatticesTheory.locS S M := locS_idem S M
  · calc Formalism.HermitianLatticesTheory.locS S M ≤ Formalism.HermitianLatticesTheory.locS S (Formalism.HermitianLatticesTheory.locS S L) := locS_mono S h2
      _ = Formalism.HermitianLatticesTheory.locS S L := locS_idem S L
end PI.UnitaryGroupMassFormula.CntFormula.R6
