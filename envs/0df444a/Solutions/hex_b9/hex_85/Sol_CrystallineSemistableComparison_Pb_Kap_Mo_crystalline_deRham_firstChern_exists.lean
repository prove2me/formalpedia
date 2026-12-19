-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.Mo.crystalline_deRham_firstChern_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:12:28.116966+00:00
-- url     : https://prove2.me/submissions/7f7a57e0-39a0-4255-b688-0e2e394f0759

import Definitions.hex_b6.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFirstChernFormula
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Theorems.hex_53.hex_8e.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rhoSys_ex
import Theorems.hex_89.hex_0b.Thm_CrystallineSemistableComparison_HT_levSys_ex
import Theorems.hex_4c.hex_d3.Thm_CrystallineSemistableComparison_Pb_Kap_kap_abs
import Theorems.hex_7d.hex_96.Thm_CrystallineSemistableComparison_facts
import Theorems.hex_00.hex_03.Thm_Formalism_BasicNotions_CmpTie_Compat_fil
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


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
theorem _root_.solution : ∃ L : KapL (l := l) (K := K) Amp, LieComplementChartContDiffAt L := by
  obtain ⟨S, hS, hC⟩ := CrystallineSemistableComparison.HT.levSys_ex (l := l) (K := K)
  obtain ⟨P⟩ := rhoSys_ex S hS hC
  obtain ⟨A⟩ := kap_abs (facts l K) (fun c => ⟨_, rfl⟩) hS P
  exact ⟨⟨A.κ, A.lin, A.lin', A.act, A.nat, A.fil, A.cup, A.one⟩, A.c1⟩
end CrystallineSemistableComparison.Pb.Kap.Mo
