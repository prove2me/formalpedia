-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.Mo.rho_lev_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:29:40.940944+00:00
-- url     : https://prove2.me/submissions/f88bac98-165d-491c-9541-9fc487dffeb4

import Definitions.hex_b6.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFirstChernFormula
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Theorems.hex_b2.hex_60.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_lev_good
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_HT_lev_good
import Theorems.hex_98.hex_6e.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_chK_good
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_T_realization_functorial
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap CrystallineSemistableComparison.Pb.Kap.Mo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
variable [FiniteDimensional ℚ_[l] K]
namespace CrystallineSemistableComparison.Pb.Kap.Mo
theorem _root_.solution : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ j m x f,
    rhoK S hS hC a j (m + 1) x f → rhoK S hS hC a j m x ((S.dB m).toAddMonoidHom.comp f) := by
  intro M a hM j m x f ⟨hM', s₀, hs₀⟩
  refine ⟨hM', ?_⟩
  obtain ⟨s₁, hs₁⟩ := chK_good S hS hC M hM (m + 1)
  obtain ⟨s₂, hs₂⟩ := chK_good S hS hC M hM m
  refine ⟨max s₀ (max s₁ s₂), fun s hs => ?_⟩
  have h := GlobalTheory.T.realization_functorial (chK S hS hC M (m + 1) s) (chK S hS hC M m s)
    (homLev S hS m M s (qb_le (hS.lev (m + 1)) M s) (qb_le (hS.lev m) M s)
      (rHof (dOf S hS hC (m + 1)) (hcOf S hS hC (m + 1)) M s) (rHof (dOf S hS hC m) (hcOf S hS hC m) M s))
    (hs₁ s (by omega)) (hs₂ s (by omega)) (lev_good S hS hC M m s)
    (show (M.HS false j).lim from x).1 f (hs₀ s (by omega))
  exact h
end CrystallineSemistableComparison.Pb.Kap.Mo
