-- Prove2me | solution 1 for GlobalTheory.SgInf.FolnerSets.AA_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:56.804691+00:00
-- url     : https://prove2.me/submissions/60d2aed8-7622-4ef9-bf70-cff14e9fb74a

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotentStatement
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_SgInf_FolnerSets_sn_mul_le
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_SgInf_FolnerSets_isUnit_det_of_mem
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FormalDegreeHaarQuotient_isUnit_det_of_mem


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
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerSets
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FolnerSets
theorem _root_.solution {S H : Set (Mat k r)} (hH : IsClosedSub k r H) {M : ℝ} (hM : ∀ h ∈ H, sn h ≤ M) {t : ℝ}
    {x : Mt k r} (hx : x ∈ AA S H t) : sn (Matrix.of x) ≤ dd k r * M * t := by
  obtain ⟨-, h, hh, hlt⟩ := hx
  have : (Matrix.of x : Mat k r) = h⁻¹ * (h * Matrix.of x) := by
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_mem (hH.1 hh)), one_mul]
  rw [this]
  exact sn_mul_le (hM _ (hH.2.2.2.2 _ hh)) hlt.le
end GlobalTheory.SgInf.FolnerSets
