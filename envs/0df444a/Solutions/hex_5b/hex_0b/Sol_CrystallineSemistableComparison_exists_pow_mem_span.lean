-- Prove2me | solution 1 for CrystallineSemistableComparison.exists_pow_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:17.817948+00:00
-- url     : https://prove2.me/submissions/481d8237-4452-4366-83e4-fca02573a801

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
import Definitions.hex_2a.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_NormLtOneOfMemMax
import Theorems.hex_5e.hex_d4.Thm_CrystallineSemistableComparison_mem_span_l_of_norm_le
import Theorems.hex_3b.hex_91.Thm_CrystallineSemistableComparison_norm_okToOC
import Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr
import Theorems.hex_6d.hex_ae.Thm_CrystallineSemistableComparison_norm_lt_one_of_irreducible
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [local instance] algZ
attribute [local instance] towZ
attribute [local instance] closZ
variable [FiniteDimensional ℚ_[l] K]
attribute [local instance] locZ
attribute [local instance] finZ
namespace CrystallineSemistableComparison
theorem _root_.solution : ∃ n : ℕ, ∀ y ∈ IsLocalRing.maximalIdeal (OK l K),
    okToOC l K y ^ l ^ n ∈ Ideal.span {((l : ℕ) : OC l)} := by
  haveI := OK_dvr (l := l) (K := K)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (OK l K)
  have h1 := norm_lt_one_of_irreducible hϖ
  have h0 : 0 < ‖((l : ℕ) : ℂ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h0 h1
  refine ⟨N, fun y hy => mem_span_l_of_norm_le _ ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hy
  obtain ⟨u, rfl⟩ := hy
  have hu : ‖((u : K) : PadicAlgCl l)‖ ≤ 1 := norm_OK_le u
  have key : ‖(((u * ϖ : OK l K) : K) : PadicAlgCl l)‖ ≤ ‖((ϖ : K) : PadicAlgCl l)‖ := by
    have e : (((u * ϖ : OK l K) : K) : PadicAlgCl l) = ((u : K) : PadicAlgCl l) * ((ϖ : K) : PadicAlgCl l) := by
      norm_cast
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  calc ‖((okToOC l K (u * ϖ) ^ l ^ N : OC l) : ℂ_[l])‖
        = ‖((okToOC l K (u * ϖ) : OC l) : ℂ_[l])‖ ^ l ^ N := by
          rw [SubmonoidClass.coe_pow, norm_pow]
    _ = ‖(((u * ϖ : OK l K) : K) : PadicAlgCl l)‖ ^ l ^ N := by rw [norm_okToOC]
    _ ≤ ‖((ϖ : K) : PadicAlgCl l)‖ ^ l ^ N := pow_le_pow_left₀ (norm_nonneg _) key _
    _ ≤ ‖((ϖ : K) : PadicAlgCl l)‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg _) h1.le (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
    _ ≤ ‖((l : ℕ) : ℂ_[l])‖ := hN.le
end CrystallineSemistableComparison
