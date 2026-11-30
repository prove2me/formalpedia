-- Prove2me | solution 1 for GlobalTheory.SgInf.KernelRe.hpk_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:09:03.720965+00:00
-- url     : https://prove2.me/submissions/e873d7f9-069c-45e9-a0ed-ec31e97b3bbc

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrableStatement
import Definitions.hex_cf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormalDegreeEqOfSchurOrthogonalityStatement
import Definitions.hex_79.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselInnerIntegralEqFormStatement
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableBesselCoefficientSmulEquivariantStatement
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalStandardSide
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.KernelRe
variable {k r : ℕ}
namespace GlobalTheory.SgInf.KernelRe
theorem _root_.solution : IsUnit (Hpk k r).det :=
  Matrix.isUnit_det_of_left_inverse (hpkFacts k r).2.1
end GlobalTheory.SgInf.KernelRe
