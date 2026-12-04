-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.Levi.exists_UA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:40:17.943526+00:00
-- url     : https://prove2.me/submissions/90e3e608-e356-4342-9e28-960795ecd17b

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_e6.hex_81.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAlg
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
omit [NumberField E]
namespace PositivityTheory.ThKG.Tow.Levi
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g g' : Matrix (Fin n) (Fin n) (AE F E)} (h1 : g * g' = 1)
    (h2 : gᵀ * incM F J * g.map (cA σ) = incM F J) : ∃ p : UA σ J, mat p = g :=
  ⟨⟨⟨g, g', h1, mul_eq_one_comm.1 h1⟩, h2⟩, rfl⟩
end PositivityTheory.ThKG.Tow.Levi
