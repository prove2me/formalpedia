-- Prove2me | solution 2 for GlobalTheory.T.continuous_wittCbInclusion_smul_weakTopology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:18.925898+00:00
-- url     : https://prove2.me/submissions/10f7d221-2d20-4612-9b12-a122a0b337e8

import Mathlib
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopology
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopologyStatement
import Theorems.hex_ba.hex_eb.Thm_GlobalTheory_WeakClosed_continuous_inclR_io_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l} {h : Good K s LL} {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} (E : EtSit P AI K s LL h W) (T : Lt K LL) {d e : ℕ} (b : LatB T d) (bO : Module.Basis (Fin e) ℤ_[l] ↥(OL LL)) (y : TW (RW LL) T), letI := twTop T b; letI := aTop (K := K) bO; Continuous fun a : AA K LL => inclR LL (E.tie.io a) • y := by
  first | exact @GlobalTheory.WeakClosed.continuous_inclR_io_smul | exact GlobalTheory.WeakClosed.continuous_inclR_io_smul | (intros; apply GlobalTheory.WeakClosed.continuous_inclR_io_smul <;> assumption)
end _root_.GlobalTheory.T
