-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.Levi.exists_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:42.980954+00:00
-- url     : https://prove2.me/submissions/9dd79e70-2b1e-49ed-86f8-ce93f39b6c13

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_e6.hex_81.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAlg
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_fb.hex_6a.Thm_PositivityTheory_ThKG_Tow_Levi_isFrA
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e6.hex_12.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Levi
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}
namespace PositivityTheory.ThKG.Tow.Levi
theorem _root_.solution (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (hH : H.IsAdapted σ B W W₁ i₀ i₁) (t : (AE F E)ˣ)
    (h₁ : UA σ W₁.J) : ∃ m : UA σ W.J, IsLevi H t h₁ m := by
  obtain ⟨m, m', e1, e2, e3, e4, e5⟩ := (isFrA hB hW hH).levi (cA_cA hB.cm) t.mul_inv h₁.1.mul_inv h₁.2
  obtain ⟨p, rfl⟩ := exists_UA e1 e2
  exact ⟨p, e3, e4, e5⟩
end PositivityTheory.ThKG.Tow.Levi
