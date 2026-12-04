-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.exists_ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:16:00.449088+00:00
-- url     : https://prove2.me/submissions/04c4c990-377a-410d-afeb-c7e48068cfa9

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Theorems.hex_b2.hex_94.Thm_PositivityTheory_ThKEnd_Grp_abs_uniq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (hN : UnipGood (unip σ W H)) {f : UA σ W.J → ℂ} (hf : IsAut f) : ∃ c, IsCT H f c := by
  obtain ⟨μ, 𝓕, h1, h2, h3⟩ := hN.ex
  have := hN.cnt
  have := hN.lc
  have := hN.sc
  exact ⟨fun h => ∫ u in 𝓕, f (u.1 * h) ∂μ, fun μ' 𝓕' k1 k2 k3 h => abs_uniq h2 h3 k2 k3 fun γ hγ x => by
    rw [Subgroup.coe_mul, mul_assoc]; exact hf.2 _ hγ _⟩
end PositivityTheory.ThKEnd.Grp
