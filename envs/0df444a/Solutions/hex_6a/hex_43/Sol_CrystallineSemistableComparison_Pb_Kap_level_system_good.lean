-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.level_system_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:11:14.258948+00:00
-- url     : https://prove2.me/submissions/ab1585e5-078a-43dd-8661-657ff7010b7f

import Mathlib
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_6d.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_unitB
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Definitions.hex_59.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgLift
import Definitions.hex_c7.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_QbLePf
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_44.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_LevelSystemGood
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_08.hex_e6.Thm_CrystallineSemistableComparison_Pb_Kap_cg_basis_pf
import Theorems.hex_84.hex_26.Thm_CrystallineSemistableComparison_Pb_Kap_cg_lift_pf
import Theorems.hex_33.hex_c3.Thm_CrystallineSemistableComparison_Pb_Kap_qb_le_pf
import Theorems.hex_38.hex_16.Thm_CrystallineSemistableComparison_Pb_Kap_unit_B_pf
import Theorems.hex_89.hex_d1.Thm_CrystallineSemistableComparison_Pb_m_fin
import Theorems.hex_c0.hex_e8.Thm_CrystallineSemistableComparison_Pb_red_tr
import Theorems.hex_e6.hex_1f.Thm_CrystallineSemistableComparison_Pb_trM_redM
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_12.hex_c0.Thm_GlobalTheory_CompanionTheory_AltForm_In_unit
import Theorems.hex_58.hex_d3.Thm_GlobalTheory_CompanionTheory_GrCech_Omega_basis
import Theorems.hex_ad.hex_c0.Thm_GlobalTheory_CompanionTheory_RedTower_trM_redM
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) (M : Model l K) (s : ℕ)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (hM : M.Sm) (U : Cov M.q) (hU : ∀ α, U.d α + m ≤ s) (hs : m ≤ s)
    (rH : ∀ n j, M.Hc false n j →ₛₗ[L.lam] HM (QA L M s) none ((l : L.A) ^ n) j)
    (hr : ∀ n j x, trM (QA L M s) none (l : L.A) n j (rH (n + 1) j x) = rH n j ((M.HS false j).r n x)) :
    (chainOf hL M s (qb_le_pf hL M s) rH).Good where
  unit := unit_B_pf (l := l) hL
  fin j := (m_fin M hM j).1
  basis j _ bs w := cg_basis_pf hL M hM s U hU j bs w
  r_tr n j x := hr n j x
  red_tr n j z := trM_redM (QA L M s) none (l : L.A) n j z
  lift j x hx := by
    obtain ⟨e, he⟩ := cg_lift_pf hL M hM s hs j
    obtain ⟨z, hz⟩ := he.1 (fun n => rH n j (x n)) (fun n => by
      exact (hr n j (x (n + 1))).trans (congrArg (rH n j) (hx n)))
    exact ⟨e, z, hz⟩
  sep j z hz := by
    obtain ⟨e, he⟩ := cg_lift_pf hL M hM s hs j
    have h0 := he.2.1 z hz
    have h1 : (chainOf hL M s (qb_le_pf hL M s) rH).b j (((l : L.A) ^ e) • z) = 0 := by
      rw [h0, map_zero]
    rw [LinearMap.map_smulₛₗ] at h1
    have hu : IsUnit ((L.ι ((l : L.A) ^ e)) : L.B) := by
      rw [map_pow, map_natCast]
      exact (unit_B_pf hL).pow e
    exact hu.smul_left_cancel.1 (by rw [smul_zero]; exact h1)
end CrystallineSemistableComparison.Pb.Kap
