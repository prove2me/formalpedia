-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LSplitPf.Sch.cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:39:16.239146+00:00
-- url     : https://prove2.me/submissions/e8c35184-4602-4f8c-b39c-7e2d4c298963

import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
import Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSplitPf LateralTheory.EtaleTrace.LSplitPf.Sch
namespace LateralTheory.EtaleTrace.LSplitPf.Sch
theorem _root_.solution {X : Scheme.{0}} (O1 O2 : X.Opens) (hcov : O1 ⊔ O2 = ⊤) :
    Sieve.ofArrows (fun b : Bool => cond b (O1 : Scheme.{0}) O2) (fun b => match b with | true => O1.ι | false => O2.ι) ∈
      Scheme.etaleTopology.{0} X := by
  apply Scheme.zariskiTopology_le_etaleTopology
  have hU : TopologicalSpace.IsOpenCover (fun b : Bool => cond b O1 O2) := by
    show ⨆ b, cond b O1 O2 = ⊤
    rw [iSup_bool_eq]; simpa using hcov
  apply GrothendieckTopology.superset_covering _ ?_ (X.openCoverOfIsOpenCover _ hU).mem_grothendieckTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro - - ⟨k⟩
  rcases k with (_ | _)
  · exact ⟨_, 𝟙 _, O2.ι, ⟨false⟩, Category.id_comp _⟩
  · exact ⟨_, 𝟙 _, O1.ι, ⟨true⟩, Category.id_comp _⟩
end LateralTheory.EtaleTrace.LSplitPf.Sch
