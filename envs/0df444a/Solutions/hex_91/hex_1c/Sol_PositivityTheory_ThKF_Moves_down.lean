-- Prove2me | solution 1 for PositivityTheory.ThKF.Moves.down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:28.586072+00:00
-- url     : https://prove2.me/submissions/281ff5c7-12b1-4b0d-b389-39db709f4a12

import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
import Definitions.hex_a1.hex_9e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CommuteConj
import Theorems.hex_bf.hex_47.Thm_PositivityTheory_ThKF_re_mul
import Theorems.hex_d4.hex_0d.Thm_PositivityTheory_ThKF_re_inv
import Theorems.hex_4c.hex_a7.Thm_PositivityTheory_ThKF_commute_conj
import Theorems.hex_2c.hex_64.Thm_PositivityTheory_ThKF_inv_rel
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKF
namespace Moves
theorem _root_.solution {B : Base F E} {m : ℕ} {Y Y₂ : Spc F E m} {g : UA σ Y.J} (h : Moves B Y Y₂ g) {k : UA σ Y.J}
    (hk : k ∈ KInf σ Y B.emb) : g⁻¹ * k * g⁻¹⁻¹ ∈ KInf σ (reS Y Y₂) B.emb :=
  ⟨re_mul (Y := Y) (re_mul (re_inv h.1) hk.1) (re_inv (re_inv h.1)),
    fun w => commute_conj (matC Y.J (B.emb w)) (inv_rel (matC Y.J (B.emb w)) (h.2 w)) (hk.2 w)⟩
end Moves
end PositivityTheory.ThKF
