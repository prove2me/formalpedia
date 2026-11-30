-- Prove2me | solution 1 for MajorityDepthThree.Exact.Glue.weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:53.254141+00:00
-- url     : https://prove2.me/submissions/ce31bc4f-ce05-40b5-a246-480282698831

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_4d.hex_87.Thm_MajorityDepthThree_Exact_minimal_extension_bound

set_option autoImplicit false

open MajorityDepthThree.Exact

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hw : Width 3 F) (R : ℝ) (hR : 0 < R) :
    partitionSum V F R ≤ coverValue (transversals V (positivePart F)) R (2 * R)⁻¹ := by
  classical
  set A := transversals V (positivePart F) with hA
  set Q : ℝ := (2 * R)⁻¹ with hQ
  have hQpos : 0 < Q := by positivity
  have hMA : ∀ U ∈ minimalSets V F, U ∈ A := by
    intro U hU
    unfold minimalSets at hU
    have hU1 := (Finset.mem_filter.mp hU).1
    unfold transversals at hU1
    rw [hA]; unfold transversals
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hU1
    refine Finset.mem_filter.mpr ⟨h1, fun c hc => h2 c ?_⟩
    unfold positivePart at hc
    exact (Finset.mem_filter.mp hc).1
  have hth0 : Threshold V F 0 := fun _ _ => Nat.zero_le _
  have key : ∀ f : Weight α, CoverFeasible A Q f → partitionSum V F R ≤ cost A R f := by
    intro f hf
    unfold partitionSum cost
    calc ∑ U ∈ minimalSets V F, R ^ U.card
        ≤ ∑ U ∈ minimalSets V F, R ^ U.card * contribution A Q f U := by
          apply Finset.sum_le_sum
          intro U hU
          have := hf.2 U (hMA U hU)
          have h0 : 0 ≤ R ^ U.card := by positivity
          nlinarith
      _ = ∑ U ∈ minimalSets V F, ∑ T ∈ A.filter (fun T => T ⊆ U),
            f T * R ^ T.card * (2 : ℝ) ^ (-((U \ T).card : ℤ)) := by
          apply Finset.sum_congr rfl
          intro U _
          unfold contribution
          rw [Finset.mul_sum]
          apply Finset.sum_congr (by ext T; simp)
          intro T hT
          have hTU : T ⊆ U := (Finset.mem_filter.mp hT).2
          have hc : U.card = T.card + (U \ T).card := by
            rw [Finset.card_sdiff_of_subset hTU]; have := Finset.card_le_card hTU; omega
          have hsub : U.card - T.card = (U \ T).card := by omega
          rw [hsub, hc, pow_add, zpow_neg, zpow_natCast, hQ, inv_pow, mul_pow]
          field_simp
      _ = ∑ T ∈ A, ∑ U ∈ (minimalSets V F).filter (fun U => T ⊆ U),
            f T * R ^ T.card * (2 : ℝ) ^ (-((U \ T).card : ℤ)) := by
          rw [Finset.sum_comm' (t' := A)
            (s' := fun T => (minimalSets V F).filter (fun U => T ⊆ U))]
          intro U T
          simp only [Finset.mem_filter]
          tauto
      _ ≤ ∑ T ∈ A, f T * R ^ T.card := by
          apply Finset.sum_le_sum
          intro T hT
          rw [← Finset.mul_sum]
          have hb := minimal_extension_bound V F 0 hv hw hth0 T hT
          have h0 : 0 ≤ f T * R ^ T.card := mul_nonneg (hf.1 T hT) (by positivity)
          nlinarith
  have hfeas : CoverFeasible A Q (fun _ => 1) := by
    refine ⟨fun _ _ => zero_le_one, fun S hS => ?_⟩
    unfold contribution
    have hmem : S ∈ A.filter (fun U => U ⊆ S) := Finset.mem_filter.mpr ⟨hS, le_rfl⟩
    have := Finset.single_le_sum (f := fun U => (1 : ℝ) * Q ^ (S.card - U.card))
      (fun U _ => by positivity) hmem
    simp only [Nat.sub_self, pow_zero, mul_one] at this
    convert this using 2
  unfold coverValue
  refine le_csInf ⟨_, ⟨fun _ => 1, hfeas, rfl⟩⟩ ?_
  rintro v ⟨f, hf, rfl⟩
  exact key f hf
