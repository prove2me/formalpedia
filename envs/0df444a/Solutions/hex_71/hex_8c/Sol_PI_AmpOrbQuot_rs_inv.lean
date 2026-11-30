-- Prove2me | solution 1 for PI.AmpOrbQuot.rs_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:57:14.546404+00:00
-- url     : https://prove2.me/submissions/57b3b2f3-0587-4029-9686-e952d3d3ff5d

import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Theorems.hex_03.hex_be.Thm_PI_AmpOrbQuot_rs_emb
import Theorems.hex_99.hex_1b.Thm_PI_AmpOrbQuot_rs_back
import Theorems.hex_38.hex_d1.Thm_PI_AmpOrbQuot_measurable_lmulM
import Theorems.hex_1d.hex_3b.Thm_PI_AmpOrbQuot_rs_val_mul
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μR : Measure (Mt k r)}
namespace PI.AmpOrbQuot
theorem _root_.solution [Fact (g ∈ UH (Hpk k r))] (hc : μR {x | Matrix.of x ∉ RStab k r g} = 0)
    (hinv : ∀ s ∈ RStab k r g, μR.map (lmulM s) = μR) :
    IsMulLeftInvariant (μR.comap (Subtype.val : RT k r g → Mt k r)) := by
  constructor
  intro a
  have hf : Measurable (fun x : RT k r g => a * x) := by
    rw [← (rs_emb g).measurable_comp_iff, rs_val_mul a]
    exact (measurable_lmulM _).comp measurable_subtype_coe
  rw [← (rs_emb g).comap_map (Measure.map (fun x => a * x) (μR.comap Subtype.val)),
    Measure.map_map (rs_emb g).measurable hf, rs_val_mul a,
    ← Measure.map_map (measurable_lmulM _) (rs_emb g).measurable, rs_back hc, hinv _ (toM_mem a)]
end PI.AmpOrbQuot
