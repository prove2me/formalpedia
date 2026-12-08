-- Prove2me | solution 3 for GlobalTheory.WordJumpsCompare.inert_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:59:39.74248+00:00
-- url     : https://prove2.me/submissions/2bec7820-f1a1-4855-9038-570b64ad55ff

import Mathlib
import Definitions.hex_9a.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnramifiedLatticeEmbeddings
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineWindowLifts
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WordJumpsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7)
theorem solution (l : ℕ) : CrystallineWindowLifts.InertInK D l ↔ UnramifiedCrystallineInputs.InertInK D.host l := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold CrystallineWindowLifts.InertInK; try unfold UnramifiedCrystallineInputs.InertInK; try unfold D.host; first | tauto | simp_all | grind | aesop)
