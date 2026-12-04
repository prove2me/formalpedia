-- Prove2me | solution 1 for GlobalTheory.T.unitaryTypeLevelFamily_isOpen_le_latticeStabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:07:02.893575+00:00
-- url     : https://prove2.me/submissions/cf8163be-cd59-4b69-be3d-bc40c25bfbbe

import Mathlib
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTypeLevelFamilyIsOpenLeLatticeStabilizer
import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFamOfNotMem
import Definitions.hex_05.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTypeLevelFamilyIsOpenLeLatticeStabilizerStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_TrIdem_levelFam_open_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.TrIdem
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V), U.u ∉ T.S → ∀ v, IsOpen (levelFam T U v : Set (GLoc D.sp.cm.sig V.gram v)) ∧ levelFam T U v ≤ Kv V v := by
  first | exact @GlobalTheory.TrIdem.levelFam_open_le | exact GlobalTheory.TrIdem.levelFam_open_le | (intros; apply GlobalTheory.TrIdem.levelFam_open_le <;> assumption)
end _root_.GlobalTheory.T
