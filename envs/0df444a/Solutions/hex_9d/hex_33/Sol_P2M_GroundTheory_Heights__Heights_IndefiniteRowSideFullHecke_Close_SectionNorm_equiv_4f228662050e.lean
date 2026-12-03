-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_equiv_4f228662050e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T23:01:30.278019+00:00
-- url     : https://prove2.me/submissions/5e5d15a7-83cd-4529-a55e-bf542019a646

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
import Theorems.hex_f9.hex_74.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_exists_lineB_13352dd5cc64
import Theorems.hex_c3.hex_28.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_kleimanNef_field_of_alt_1051b3c440e9
import Theorems.hex_bc.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_finiteTwists_degree_form_of_first_195c60833ee5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
theorem _root_.solution (hM : GroundTheory.Heights₂.Heights.ChartMetric.Statement) :
    GroundTheory.Heights₂.Heights.SectionNorm.Statement ↔
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm.Statement :=
  ⟨finiteTwists_degree_form_of_first fun _ _ _ _ _ D G Γ N hN ↦ exists_lineB hM D G Γ N hN, kleimanNef_field_of_alt⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
