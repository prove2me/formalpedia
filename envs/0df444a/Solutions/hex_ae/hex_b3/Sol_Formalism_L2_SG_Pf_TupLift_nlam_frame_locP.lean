-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupLift.nlam_frame_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:03:53.628592+00:00
-- url     : https://prove2.me/submissions/1fab918a-b668-4b74-a0ea-3e218cf1e581

import Mathlib
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Definitions.hex_41.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupGlob
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e7.hex_c2.Thm_Formalism_L2_SG_Pf_Act_xlam_le_locP
import Theorems.hex_d7.hex_81.Thm_Formalism_L2_SG_Pf_NLam_Apart
import Theorems.hex_ab.hex_e0.Thm_Formalism_L2_SG_Pf_frame_castSucc_td
import Theorems.hex_c4.hex_de.Thm_Formalism_L2_SG_Pf_frame_last_td
import Theorems.hex_4e.hex_55.Thm_Formalism_L2_SG_Pf_frame_mem_locP_Apart
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_8f.hex_8e.Thm_Formalism_L2_SG_Pf_gmap_locP
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
import Theorems.hex_3e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Pf.TupOrb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.TupLift
theorem _root_.solution {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {T' : E} {F₁ : LFlag S r T'}
    (hL : IsLift Λ F₁) (hC : IsFixedConv Λ g F₁) {m : S.V ≃ₗ[E] S.V} (hm : m ∈ NLam Λ F₁)
    (P : HeightOneSpectrum (𝓞 E)) (hg : (g : 𝓞 E) ∈ P.asIdeal) (b : Fin (r + 1)) :
    m (frame F₁ b) ∈
      (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 E) (Set.range (frame F₁)))) := by
  have := P.isPrime
  have hA : Formalism.L2.SG.Pf.Apart Λ F₁ ≤
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 E) (Set.range (frame F₁))) := by
    refine sup_le ?_ ?_
    · exact Formalism.L2.SG.Pf.Act.xlam_le_locP Λ g hC P hg (fun a =>
        Formalism.L2.SG.Pf.le_locP' _ _ (Submodule.subset_span ⟨a.castSucc, Formalism.L2.SG.Pf.frame_castSucc_td F₁ a⟩))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Formalism.L2.SG.Pf.le_locP' _ _
        (Submodule.subset_span ⟨Fin.last _, (Formalism.L2.SG.Pf.frame_last_td F₁).trans hL.2.symm⟩)
  have h0 := Formalism.L2.SG.Pf.frame_mem_locP_Apart hL hC P hg b
  have h1' : m (frame F₁ b) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.L2.SG.Pf.Apart Λ F₁) := by
    rw [← Formalism.L2.SG.Pf.NLam_Apart hm hL, Formalism.L2.SG.Pf.gmap_locP]
    exact (Formalism.L2.SG.Pf.gmap_apply_mem m _ _).2 h0
  exact Formalism.L2.SG.Pf.locP_le_locP' hA h1'
end Formalism.L2.SG.Pf.TupLift
