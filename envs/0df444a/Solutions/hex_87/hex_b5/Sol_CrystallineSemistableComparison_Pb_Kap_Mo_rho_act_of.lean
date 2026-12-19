-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.Mo.rho_act_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:58:53.100053+00:00
-- url     : https://prove2.me/submissions/82a1facb-5345-4d6a-bac6-3ac8883ded0f

import Definitions.hex_b6.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFirstChernFormula
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Theorems.hex_98.hex_6e.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_chK_good
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_T_realization_functorial
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5f.hex_ec.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_5120b5ecd0b0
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
theorem _root_.solution (hG : ∀ (M : Model l K) m s g, (homGal (hS.lev m) g M s (qb_le (hS.lev m) M s) (rHof (dOf S hS hC m) (hcOf S hS hC m) M s)).Good) : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ j m (g : K.fixingSubgroup) x f,
    rhoK S hS hC a j m x f → rhoK S hS hC a j m (((dat Amp).H a).act j g x) (((S.L m).σB g).toAddMonoidHom.comp f) := by
  intro M a hM j m g x f ⟨hM', s₀, hs₀⟩
  obtain ⟨s₁, hs₁⟩ := chK_good S hS hC M hM m
  refine ⟨hM', max s₀ s₁, fun s hs => ?_⟩
  exact GlobalTheory.T.realization_functorial (chK S hS hC M m s) (chK S hS hC M m s) (homGal (hS.lev m) g M s (qb_le (hS.lev m) M s) (rHof (dOf S hS hC m) (hcOf S hS hC m) M s))
    (hs₁ s (by omega)) (hs₁ s (by omega)) (hG M m s g) (show (M.HS false j).lim from x).1 f (hs₀ s (by omega))
end CrystallineSemistableComparison.Pb.Kap.Mo
