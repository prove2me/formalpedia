-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.idem_vmv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:51:32.973279+00:00
-- url     : https://prove2.me/submissions/f5202f0e-3a18-483d-b473-2890cc199801

import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
variable {e} {ν : kˣ →* ℂˣ} {L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W}
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {m : Type} [Fintype m] {x c : m → k} (hc : c ⬝ᵥ x = 1) : vecMulVec x c * vecMulVec x c = vecMulVec x c := by
  rw [vecMulVec_mul_vecMulVec, hc, one_smul]
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
