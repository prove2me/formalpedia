-- Prove2me | solution 1 for PositivityTheory.ThKCT.So.exists_polM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:34.256509+00:00
-- url     : https://prove2.me/submissions/e806148f-2ec5-426b-86c4-a91d992ac218

import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
import Theorems.hex_47.hex_73.Thm_PositivityTheory_ThKCT_So_dopL_ph
import Theorems.hex_2b.hex_4c.Thm_PositivityTheory_ThKCT_So_mem_vacE
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fa.hex_f4.Thm_PositivityTheory_ThKCT_So_dopL_mem
import Theorems.hex_fd.hex_0f.Thm_PositivityTheory_ThKCT_So_fil_mono
import Theorems.hex_19.hex_84.Thm_PositivityTheory_ThKCT_So_fil_step
import Theorems.hex_27.hex_b4.Thm_PositivityTheory_ThKOwn_KPol_actsD_dop
import Theorems.hex_7f.hex_c7.Thm_PositivityTheory_ThKOwn_KPol_actsD_unique
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD PositivityTheory.ThKG.Tow.Levi
open scoped TensorProduct Classical Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
variable (M : Model σ X W) {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKCT.So
theorem _root_.solution (hψ : IsStd ψ) {τ : ∀ w : InfinitePlace F, EmbOver E w} {f} (hf : f ∈ M.Pol ψ τ) : ∃ m, f ∈ polM M τ m := by
  have hd : Directed (· ≤ ·) (polM M τ) := (fil_mono _ _).directed_le
  rw [← Submodule.mem_iSup_of_directed _ hd]
  refine (sInf_le ⟨fun f₀ ⟨ε, hε⟩ => ?_, fun u hu f hf f₁ h => ?_⟩ : M.Pol ψ τ ≤ ⨆ m, polM M τ m) hf
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem ε ((mem_vacE M).2 fun u u' h => ?_))
    exact hε u u' h.1 h.2.1 h.2.2 _ _ (actsD_dop M hψ h.1 f₀) (actsD_dop M hψ h.2.1 f₀)
  · obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hd).1 hf
    rw [actsD_unique M hψ hu h, ← dopL_ph]
    exact Submodule.mem_iSup_of_mem (m + 1) (fil_step _ _ hm (dopL_mem _ _ _ _))
end PositivityTheory.ThKCT.So
