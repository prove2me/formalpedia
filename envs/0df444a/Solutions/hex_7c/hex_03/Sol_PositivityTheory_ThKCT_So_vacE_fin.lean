-- Prove2me | solution 1 for PositivityTheory.ThKCT.So.vacE_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:17.967654+00:00
-- url     : https://prove2.me/submissions/ae49a979-d984-43bb-a7a0-8adcadf5b5b3

import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
import Theorems.hex_e9.hex_2e.Thm_PositivityTheory_ThKCT_So_exists_mat_inf
import Theorems.hex_d8.hex_3b.Thm_PositivityTheory_ThKCT_So_lamF_inj
import Theorems.hex_e9.hex_34.Thm_PositivityTheory_ThKCT_So_exists_ph
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_39.hex_d5.Thm_PositivityTheory_ThKCT_So_vacs_fin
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
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (ε : InfinitePlace F → ℤˣ) :
    FiniteDimensional ℂ (vacE M τ ε) := by
  refine vacs_fin _ (lamF_inj _) _ fun p => ?_
  obtain ⟨u, hu, rfl⟩ := exists_ph M p
  obtain ⟨u', hu', e⟩ := exists_mat_inf h τ fun w => (((ε w : ℤ) : ℂ) * Complex.I) • (X.θ w * u.map (piInf (τ w)) * (W.θ w)ᵀ)
  exact ⟨_, ⟨u, u', ⟨hu, hu', e⟩, rfl⟩, rfl⟩
end PositivityTheory.ThKCT.So
