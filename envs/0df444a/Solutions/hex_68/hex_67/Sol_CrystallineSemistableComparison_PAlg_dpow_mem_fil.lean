-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.dpow_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:17:26.741413+00:00
-- url     : https://prove2.me/submissions/f523b9fb-6b95-4bb6-960a-128de720a236

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_3d.hex_4a.Thm_CrystallineSemistableComparison_PAlg_isPd_pdFil
import Theorems.hex_2b.hex_5e.Thm_CrystallineSemistableComparison_PAlg_mkAcr_surjective
import Theorems.hex_b1.hex_e2.Thm_CrystallineSemistableComparison_RL_filtration_multiplicative
import Theorems.hex_14.hex_ef.Thm_CrystallineSemistableComparison_RL_pdi
import Theorems.hex_7e.hex_2f.Thm_GlobalTheory_CompanionTheory_PerfFil_GradedFiltration_mkAcr_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (n k : ℕ) {x : A.Acr n} (hx : x ∈ A.Fil n 1) : (A.pdFil n).dpow k x ∈ A.Fil n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [(RL.filtration_multiplicative A).2.2.2.2.2.2.1]; trivial
  rw [(RL.filtration_multiplicative A).2.2.2.2.1] at hx
  obtain ⟨x, hx', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (A.mkAcr_surjective n)).1 hx
  obtain ⟨y, -, hy⟩ := (RL.pdi A).1 x hx' k hk.ne'
  rw [(A.isPd_pdFil n).2 k x y hx' hy, (RL.filtration_multiplicative A).2.2.2.2.1]
  exact Ideal.mem_map_of_mem _ ((RL.pdi A).2.2 x hx' k y hy)
end CrystallineSemistableComparison.PAlg
