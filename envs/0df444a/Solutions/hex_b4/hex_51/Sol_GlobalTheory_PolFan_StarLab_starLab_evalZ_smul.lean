-- Prove2me | solution 1 for GlobalTheory.PolFan.StarLab.starLab_evalZ_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:39.088302+00:00
-- url     : https://prove2.me/submissions/d4a0ecfe-77af-42e6-8273-9cf330767a7b

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcell
import Definitions.hex_04.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarLabEvalZOfEqOne
import Theorems.hex_82.hex_72.Thm_GlobalTheory_PolFan_StarLab_starLab_eval
import Theorems.hex_3b.hex_3e.Thm_GlobalTheory_PolFan_StarLab_isCentreRay_smul_iff
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarLab
variable {O : Type} [CommRing O]
variable {X : Type} [AddCommGroup X]
namespace GlobalTheory.PolFan.StarLab
theorem _root_.solution (lab w : InvFun O) [Module O X] [Module.Finite O X] [Module.Projective O X]
    (β : LinearMap.BilinForm ℤ X) {k : ℕ} (hk : 0 < k) (hlab : lab.evalZ ((k : ℤ) • β) = lab.evalZ β) :
    (starLab lab w).evalZ ((k : ℤ) • β) = (starLab lab w).evalZ β := by
  unfold InvFun.evalZ at hlab ⊢
  rw [starLab_eval, starLab_eval, hlab]
  by_cases hc : IsCentreRay w X (fun a b => (β a b : ℝ))
  · rw [if_pos ((isCentreRay_smul_iff w β hk).2 hc), if_pos hc]
  · rw [if_neg (mt (isCentreRay_smul_iff w β hk).1 hc), if_neg hc]
end GlobalTheory.PolFan.StarLab
