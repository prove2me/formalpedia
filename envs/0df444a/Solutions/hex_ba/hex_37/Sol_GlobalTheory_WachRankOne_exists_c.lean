-- Prove2me | solution 1 for GlobalTheory.WachRankOne.exists_c
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:04:05.847187+00:00
-- url     : https://prove2.me/submissions/87858da9-6a1a-45e4-bbaf-acb4e7a4e39e

import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Mathlib
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
theorem _root_.solution {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] (p : ℕ) (u : Oˣ)
    (hu : (u : O) = 1 + (p : O)) :
    ∃ c : ℤ → O, ∀ a : ℤ, (p : LL) * algebraMap O LL (c a) = 1 - (1 + (p : LL)) ^ a  := by
  have nat : ∀ n : ℕ, ∃ w : O, ((u ^ n : Oˣ) : O) - 1 = (p : O) * w := by
    intro n
    refine ⟨∑ i ∈ Finset.range n, (u : O) ^ i, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← geom_sum_mul, hu]
    ring
  have key : ∀ a : ℤ, ∃ w : O, ((u ^ a : Oˣ) : O) - 1 = (p : O) * w := by
    intro a
    rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
    · simpa using nat n
    · obtain ⟨w, hw⟩ := nat n
      refine ⟨-(((u ^ n)⁻¹ : Oˣ) : O) * w, ?_⟩
      rw [zpow_neg, zpow_natCast]
      have hv : (((u ^ n)⁻¹ : Oˣ) : O) * ((u ^ n : Oˣ) : O) = 1 := Units.inv_mul _
      linear_combination hv + (-(((u ^ n)⁻¹ : Oˣ) : O)) * hw
  refine ⟨fun a => -(Classical.choose (key a)), fun a => ?_⟩
  have h := Classical.choose_spec (key a)
  have e : (1 + (p : LL)) = ((Units.map (algebraMap O LL).toMonoidHom u : LLˣ) : LL) := by
    simp [hu]
  have e2 : ((Units.map (algebraMap O LL).toMonoidHom (u ^ a) : LLˣ) : LL) = (1 + (p : LL)) ^ a := by
    rw [e, map_zpow, Units.val_zpow_eq_zpow_val]
  have e3 : ((Units.map (algebraMap O LL).toMonoidHom (u ^ a) : LLˣ) : LL) = algebraMap O LL ((u ^ a : Oˣ) : O) := rfl
  rw [← e2, e3, map_neg, mul_neg, ← map_natCast (algebraMap O LL) p, ← map_mul, ← h, map_sub, map_one]
  ring

