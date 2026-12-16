-- Prove2me | solution 1 for GlobalTheory.ShareOn.OneFrame.exists_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:16:58.886514+00:00
-- url     : https://prove2.me/submissions/9072b852-babb-4e14-9866-27a0dc765e51

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_63.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMove
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
import Definitions.hex_5f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotAntiIsometryOfTriangularRelatedPeriods
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9e.hex_3c.Thm_GlobalTheory_DualLat_mem_one_iff
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_AA_ne_zero
import Theorems.hex_31.hex_81.Thm_GlobalTheory_LatVacFull_AA_ne_zero
import Theorems.hex_92.hex_0e.Thm_GlobalTheory_MarkCoset_AA_ne_zero
import Theorems.hex_77.hex_fd.Thm_GlobalTheory_ModelLatticeCheck_AA_ne_zero
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_95.hex_af.Thm_GlobalTheory_UnRep_ClassFin_mem_one_iff
import Theorems.hex_97.hex_65.Thm_GlobalTheory_VacUnique_Den_AA_ne_zero
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.OneFrame
open NumberField Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
namespace GlobalTheory.ShareOn.OneFrame
theorem _root_.solution (D : D7) {I : Ideal (𝓞 D.host.E)} (hI : I ≠ ⊥) :
    ∃ (s α : D.host.E) (m : 𝓞 D.host.E), (∀ a ∈ D.host.AA, ∃ c : 𝓞 D.host.E, (c : D.host.E) = s * a) ∧
      α ∈ D.host.AA ∧ m ∈ I ∧ s * α + (m : D.host.E) = 1 := by
  obtain ⟨s, hs⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq (K := D.host.E) (a := (I : FractionalIdeal _ _))
    (b := D.host.AA) (c := 1) FractionalIdeal.coeIdeal_le_one (FractionalIdeal.coeIdeal_ne_zero.2 hI)
    (GlobalTheory.ModelLatticeCheck.AA_ne_zero D)
  have h1 : (1 : D.host.E) ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) +
      FractionalIdeal.spanSingleton _ s * D.host.AA := by
    rw [hs]; exact FractionalIdeal.one_mem_one _
  obtain ⟨u, hu, w, hw, huw⟩ := (FractionalIdeal.mem_add _ _ _).1 h1
  obtain ⟨m, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨α, hα, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hw
  refine ⟨s, α, m, fun a ha => ?_, hα, hm, by rw [add_comm]; exact huw⟩
  have h2 : s * a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
    rw [← hs]
    exact (FractionalIdeal.mem_add _ _ _).2 ⟨0, FractionalIdeal.zero_mem _, s * a,
      FractionalIdeal.mem_singleton_mul.2 ⟨a, ha, rfl⟩, zero_add _⟩
  exact (FractionalIdeal.mem_one_iff _).1 h2
end GlobalTheory.ShareOn.OneFrame
