-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.cg_lift_pf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:52:22.436924+00:00
-- url     : https://prove2.me/submissions/eacfd878-8abd-4c30-8ef1-ab8dcac5ba51

import Mathlib
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_59.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgLift
import Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr
import Theorems.hex_b1.hex_11.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerLiftFacts_dividedPowerFiltration_bot
import Theorems.hex_63.hex_0d.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerLiftFacts_dividedPowerFiltration_zero
import Theorems.hex_f4.hex_30.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerLiftFacts_divides
import Theorems.hex_03.hex_65.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerLiftFacts_l_ne_zero
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex
import Theorems.hex_8f.hex_b3.Thm_CrystallineSemistableComparison_Pb_liftA
import Theorems.hex_0c.hex_8d.Thm_CrystallineSemistableComparison_Pb_sm_proper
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
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {m : ℕ}
open DividedPowerLiftFacts
theorem solution [FiniteDimensional ℚ_[l] K] {L : Lev R m} (hL : L.Good) (M : Model l K) (hM : M.Sm) (s : ℕ) (hs : m ≤ s)
    (j : ℕ) : ∃ e : ℕ, LiftP (QA L M s) (l : L.A) s j e := by
  have hdvr : IsDiscreteValuationRing (OK l K) := OK_dvr
  have hdiv : ∀ a : OK l K, a ≠ 0 → ∃ k : ℕ, a ∣ (l : OK l K) ^ k := divides
  have hs1 : 1 ≤ s := le_trans hL.pos hs
  have htf : TFBase (dividedPowersBot (OK l K)) l s :=
    { nil := dividedPowerFiltration_bot s hs1
      tf := by
        intro r x hx
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · rw [dividedPowerFiltration_zero]; exact Submodule.mem_top
        · rw [dividedPowerFiltration_bot r hr, Ideal.mem_bot] at hx ⊢
          exact (mul_eq_zero.1 hx).resolve_left l_ne_zero
      dv := by
        intro n hn
        have hn' : ((n : ℕ) : OK l K) ≠ 0 := by
          intro h
          have h1 := congrArg (fun z : OK l K => ((z : K) : PadicAlgCl l)) h
          have h2 : ((n : ℕ) : PadicAlgCl l) = 0 := by simpa using h1
          exact hn (by exact_mod_cast h2)
        obtain ⟨k, u, hu⟩ := hdiv _ hn'
        exact ⟨k, u, hu.symm⟩ }
  have : IsProper M.p := sm_proper hM
  obtain ⟨U⟩ := (cov_ex M.p).1 hM.2
  exact liftA (O := OK l K) (A := L.A) L.γ l s s hdiv htf (hL.lat s hs) le_rfl
    M.p U {⊤} sSup_singleton j
