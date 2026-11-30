-- Prove2me | solution 1 for LateralTheory.EtaleTrace.StepPf.jet_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:31:40.709076+00:00
-- url     : https://prove2.me/submissions/e0d8b25b-d6ad-4a58-af6a-afb919f08258

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_8a.hex_1f.Def_Development_EtaleCohomology_EtaleTrace_StepPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.StepPf
namespace LateralTheory.EtaleTrace.StepPf
theorem _root_.solution {k K : Type} [Field k] [Field K] [Algebra k K] (a b : K) (c : k) :
    ((a - algebraMap k K c * b), KaehlerDifferential.D k K (a - algebraMap k K c * b)) =
      (a, KaehlerDifferential.D k K a) - (algebraMap k K c) • (b, KaehlerDifferential.D k K b) := by
  ext
  · simp [Algebra.smul_def]
  · simp [Derivation.leibniz]
end LateralTheory.EtaleTrace.StepPf
