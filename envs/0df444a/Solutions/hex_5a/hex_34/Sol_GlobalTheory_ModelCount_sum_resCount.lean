-- Prove2me | solution 1 for GlobalTheory.ModelCount.sum_resCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:50.185505+00:00
-- url     : https://prove2.me/submissions/4358a0ca-57ea-4e88-954e-6caa78804991

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_1a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightSubquotientModelMemResiduesStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusionStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmeticStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityLatticeCountRelationStatement
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCount
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ModelCount
namespace GlobalTheory.ModelCount
theorem _root_.solution {k : Type} [Field k] (U : Multiset ℤ) (w a : ℤ) (L : ℕ) (p : ℤ → Prop) [DecidablePred p]
    (h : ∀ u ∈ U, (p u → a ≤ u ∧ u < a + L) ∧
      ∀ y : ℤ, a ≤ y → y < a + L → (u : k) = (y : k) → u = y ∧ p u) :
    ∑ j ∈ Finset.range L, resCount U w ((a + j - w : ℤ) : k) = Multiset.card (U.filter p) := by
  classical
  induction U using Multiset.induction_on with
  | empty => simp [resCount]
  | cons u U ih =>
    have hU := ih (fun v hv => h v (Multiset.mem_cons_of_mem hv))
    have hu := h u (Multiset.mem_cons_self u U)
    have split : ∀ x : k, resCount (u ::ₘ U) w x =
        (if ((u - w : ℤ) : k) = x then 1 else 0) + resCount U w x := by
      intro x
      unfold resCount
      rw [Multiset.filter_cons, Multiset.card_add]
      split_ifs <;> simp
    simp only [split]
    rw [Finset.sum_add_distrib, hU, Multiset.filter_cons, Multiset.card_add]
    congr 1
    have tr : ∀ j : ℕ, (((u - w : ℤ) : k) = ((a + j - w : ℤ) : k)) ↔ ((u : k) = ((a + j : ℤ) : k)) := by
      intro j
      push_cast
      exact sub_left_inj
    by_cases hp : p u
    · rw [if_pos hp, Multiset.card_singleton]
      obtain ⟨ha, hb⟩ := hu.1 hp
      rw [Finset.sum_eq_single (u - a).toNat]
      · rw [if_pos]
        rw [tr]
        congr 1
        omega
      · intro j _ hj
        rw [if_neg]
        intro hc
        have := (hu.2 (a + j) (by omega) (by have := Finset.mem_range.mp ‹j ∈ Finset.range L›; omega) ((tr j).mp hc)).1
        omega
      · intro hn
        exfalso
        exact hn (Finset.mem_range.mpr (by omega))
    · rw [if_neg hp, Multiset.card_zero]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro hc
      have hj' := Finset.mem_range.mp hj
      exact hp (hu.2 (a + j) (by omega) (by omega) ((tr j).mp hc)).2
end GlobalTheory.ModelCount
