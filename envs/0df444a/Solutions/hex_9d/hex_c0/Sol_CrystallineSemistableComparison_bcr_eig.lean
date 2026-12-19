-- Prove2me | solution 1 for CrystallineSemistableComparison.bcr_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:26:38.238157+00:00
-- url     : https://prove2.me/submissions/ab198d22-d532-41fd-b5e4-39d4789a8364

import Mathlib
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_c0.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrystallineSemistableComparison
import Theorems.hex_ae.hex_b4.Thm_P2M_CrystallineSemistableComparison_all_of__D_8a313beb9221
import Theorems.hex_4a.hex_71.Thm_CrystallineSemistableComparison_galB_eigen
import Theorems.hex_e6.hex_e0.Thm_CrystallineSemistableComparison_bcr_eq
import Theorems.hex_a5.hex_a7.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_eigen
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
local notation "ιB" => ACris.iotaB (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one
set_option maxHeartbeats 1600000
namespace CrystallineSemistableComparison
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (x : BdR l) (hx : x ∈ Bcr l) (hx0 : x ≠ 0)
    (he : ∀ g : K.fixingSubgroup, ∃ z : ℚ_[l], σD g.1 x = qQ l z * x) : ∃ y ∈ Bcr l, x * y = 1 := by
  rw [bcr_eq] at hx
  obtain ⟨b, rfl⟩ := hx
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero _)
  obtain ⟨u, hu⟩ := ACris.isUnit_of_galB_eigen (K := K) (untilt_epsilon (p := l))
    untilt_frobeniusEquiv_symm_epsilon_ne_one hb0
    (galB_eigen b (all_of_σD (P := fun y => ∃ z : ℚ_[l], y = qQ l z * ιB b) he))
  refine ⟨ιB ↑u⁻¹, ?_, ?_⟩
  · rw [bcr_eq]
    exact ⟨_, rfl⟩
  · rw [← hu, ← map_mul, Units.mul_inv, map_one]
end CrystallineSemistableComparison
