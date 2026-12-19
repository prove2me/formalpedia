-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.cupOf_rHof_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:58:26.535125+00:00
-- url     : https://prove2.me/submissions/42d9e1c2-617c-419f-8628-43ec521f2cdc

import Mathlib
import Definitions.hex_24.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_CupZnApply
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_ReductionChangeLevel
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Definitions.hex_9d.hex_9a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_CupGood
import Theorems.hex_ff.hex_29.Thm_CrystallineSemistableComparison_Pb_Kap_cg_r
import Theorems.hex_04.hex_18.Thm_CrystallineSemistableComparison_Pb_Kap_cg_red
import Theorems.hex_5d.hex_a5.Thm_CrystallineSemistableComparison_Pb_Kap_cg_b
import Theorems.hex_63.hex_09.Thm_CrystallineSemistableComparison_Pb_Kap_cg_mu
import Theorems.hex_05.hex_6a.Thm_CrystallineSemistableComparison_Pb_Kap_cg_tS
import Theorems.hex_88.hex_fb.Thm_CrystallineSemistableComparison_Pb_Kap_cg_oneS
import Theorems.hex_51.hex_9d.Thm_CrystallineSemistableComparison_Pb_Kap_cg_one_r
import Theorems.hex_77.hex_3d.Thm_CrystallineSemistableComparison_Pb_Kap_cg_one_b
import Theorems.hex_60.hex_56.Thm_CrystallineSemistableComparison_Pb_Kap_CupProductChain_cg_b
import Theorems.hex_20.hex_fc.Thm_CrystallineSemistableComparison_Pb_Kap_CupProductChain_cg_mu
import Theorems.hex_a1.hex_74.Thm_CrystallineSemistableComparison_Pb_Kap_CupProductChain_cg_oneS
import Theorems.hex_ce.hex_82.Thm_CrystallineSemistableComparison_Pb_Kap_CupProductChain_cg_one_b
import Theorems.hex_f4.hex_c3.Thm_CrystallineSemistableComparison_Pb_Kap_CupProductChain_cg_one_r
import Theorems.hex_97.hex_2a.Thm_CrystallineSemistableComparison_Pb_Kap_CupProductChain_cg_red
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_bf.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RHof
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Theorems.hex_a1.hex_86.Thm_CrystallineSemistableComparison_Pb_Kap_cupS_apply
import Theorems.hex_6d.hex_e0.Thm_CrystallineSemistableComparison_Pb_Kap_cupZn_apply
import Theorems.hex_3e.hex_71.Thm_CrystallineSemistableComparison_Pb_red_cup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_0a.Thm_CrystallineSemistableComparison_CupAbs_om_cup

/- Private copy of CrystallineSemistableComparison.Pb.Kap.CupProductChain.cg_r with its own proof. -/
section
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
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c))
open CrystallineSemistableComparison.Pb.Kap.CupProductChain
namespace CrystallineSemistableComparison.Pb.Kap.CupProductChain
private theorem _root_.CrystallineSemistableComparison.Pb.Kap.CupProductChain.cg_r (n i j : ℕ) (x : M.Hc false n i) (y : M.Hc false n j) :
    rHof d hc M s n (i + j) (cupS M n i j x y) = cupZn L M s n i j (rHof d hc M s n i x) (rHof d hc M s n j y) := by
  refine (congrArg (rHof d hc M s n (i + j)) (cupS_apply M n i j x y)).trans ?_
  refine Eq.trans ?_ (cupZn_apply L M s n i j _ _).symm
  exact (red_cup (d n) M.p s {⊤} ((PAlg.base l).cris n) L.lam (hc n) none).1 rfl x y
end CrystallineSemistableComparison.Pb.Kap.CupProductChain
end
end

/- Private copy of CrystallineSemistableComparison.Pb.Kap.CupProductChain.cg_tS with its own proof. -/
section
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
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c))
open CrystallineSemistableComparison.Pb.Kap.CupProductChain
namespace CrystallineSemistableComparison.Pb.Kap.CupProductChain
private theorem _root_.CrystallineSemistableComparison.Pb.Kap.CupProductChain.cg_tS (n i j : ℕ) (x : M.Hc false (n + 1) i) (y : M.Hc false (n + 1) j) :
    (M.HS false (i + j)).r n (cupS M (n + 1) i j x y) = cupS M n i j ((M.HS false i).r n x) ((M.HS false j).r n y) := by
  refine (congrArg ((M.HS false (i + j)).r n) (cupS_apply M (n + 1) i j x y)).trans ?_
  refine Eq.trans ?_ (cupS_apply M n i j _ _).symm
  exact CrystallineSemistableComparison.CupAbs.om_cup _ _ _ rfl x y
end CrystallineSemistableComparison.Pb.Kap.CupProductChain
end
end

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
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c))
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution : (cupOf hL M s hQ (rHof d hc M s)).Good :=
  ⟨cg_r M s d hc, cg_red M s, cg_b hL M s hQ, cg_mu M s, cg_tS M, cg_oneS M, cg_one_r M s d hc, cg_one_b hL M s hQ⟩
end CrystallineSemistableComparison.Pb.Kap
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
