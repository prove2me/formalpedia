-- Prove2me | solution 1 for CrystallineSemistableComparison.fc_range_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:30.332992+00:00
-- url     : https://prove2.me/submissions/b9bcc62d-b683-473e-94c2-f31e82f62624

import Mathlib
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub
import Theorems.hex_17.hex_b0.Thm_CrystallineSemistableComparison_fc_isUnit_sub
import Theorems.hex_13.hex_fc.Thm_P2M_CrystallineSemistableComparison_fc___c_975846c5912a
import Theorems.hex_53.hex_d2.Thm_CrystallineSemistableComparison_iC_mem_bcr
import Theorems.hex_b7.hex_4c.Thm_CrystallineSemistableComparison_l_ne
import Theorems.hex_8e.hex_08.Thm_CrystallineSemistableComparison_linv_mem_bcr
import Theorems.hex_8d.hex_ec.Thm_CrystallineSemistableComparison_tinv_mem_bcr
import Theorems.hex_33.hex_8a.Thm_DeRhamTwist_Twist_tQ_ne
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_MemLoc_KerAll_l_ne
import Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
import Theorems.hex_01.hex_fe.Thm_PositivityTheory_LocInh_IsFrac_hom_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison
theorem _root_.solution : (period_ring_base.ι l).range ≤ Bcr l := by
  have key : ∀ {A : Type} [CommRing A] {a t : A} (ι : Loc2 a t →+* BdR l) (f : A →+* BdR l)
      (hf : ∀ x, f x ∈ Bcr l) (ha : IsUnit ((f.codRestrict (Bcr l) hf) a))
      (ht : IsUnit ((f.codRestrict (Bcr l) hf) t))
      (hc : ∀ x, ι (Loc2.mk₀ a t x) = f x), ι.range ≤ Bcr l := by
    intro A _ a t ι f hf ha ht hc
    have hg : (Bcr l).subtype.comp (Loc2.lift (f.codRestrict (Bcr l) hf) ha ht) = ι :=
      Loc2.hom_ext (fun x => by
        rw [RingHom.comp_apply, Loc2.lift_mk₀]
        exact (hc x).symm)
    rintro _ ⟨x, rfl⟩
    rw [← hg]
    exact (Loc2.lift _ ha ht x).2
  refine key (period_ring_base.ι l) (iC l) (fun a => iC_mem_bcr a) ?_ ?_ fc_ι_c
  · have e : iC l (l : ACris.ACris ℂ_[l] l) = (l : BdR l) := map_natCast _ l
    exact fc_isUnit_sub (Bcr l) (x := iC l (l : ACris.ACris ℂ_[l] l)) (iC_mem_bcr _) (by rw [e]; exact linv_mem_bcr)
      (by rw [e]; exact l_ne)
  · exact fc_isUnit_sub (Bcr l) (x := iC l (tA l)) (iC_mem_bcr _) tinv_mem_bcr DeRhamTwist.Twist.tQ_ne
end CrystallineSemistableComparison
