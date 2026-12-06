-- Prove2me | solution 1 for P07EffectiveEightPairingRankAtLeastTwelve
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T18:01:19.514257+00:00
-- url     : https://prove2.me/submissions/1504be97-7e3b-4c7c-bda6-2623c50a042f

import Theorems.hex_86.hex_e8.Thm_P07NormalizedPairingRankElevenToTen
import Theorems.hex_c0.hex_60.Thm_P07GeneralNormalizedRankTenNotEffectiveEight
import Theorems.hex_9c.hex_52.Thm_P07ZeroMixedEffectiveEightRankTwelve
import Theorems.hex_94.hex_59.Thm_P07PermutationPreservesPairingAndContractionRanks
import Theorems.hex_d4.hex_7b.Thm_P07FourFormShearNormalization
import Theorems.hex_78.hex_2b.Thm_P07NormalizationPreservesPairingRank
import Theorems.hex_05.hex_a5.Thm_P07ShearNormalizationPreservesEffectiveEight
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07FourForm.Permutation
open P07FourForm.Normalize (A normalize)

theorem global_pairing_rename_rank (g : Support → Field) (σ : Equiv.Perm (Fin 8)) :
    (pairing (rename g σ)).rank = (pairing g).rank :=
  (P07PermutationPreservesPairingAndContractionRanks g σ).1

theorem global_contraction_rename_rank (g : Support → Field) (σ : Equiv.Perm (Fin 8)) :
    Module.finrank Field (LinearMap.range (contractionLinear (rename g σ))) =
      Module.finrank Field (LinearMap.range (contractionLinear g)) :=
  (P07PermutationPreservesPairingAndContractionRanks g σ).2

theorem exists_block_permutation (s : Support) (hs4 : s.card = 4)
    (hs2 : (s ∩ A).card = 2) :
    ∃ σ : Equiv.Perm (Fin 8), A.map σ.toEmbedding = A ∧
      ({0,1,4,5} : Support).map σ.toEmbedding = s := by
  classical
  let base : Support := {0,1,4,5}
  have hinside : (base.subtype (· ∈ A)).card = (s.subtype (· ∈ A)).card := by
    rw [Finset.card_subtype, Finset.card_subtype, Finset.filter_mem_eq_inter,
      Finset.filter_mem_eq_inter, hs2]
    decide
  have houtside : (base.subtype (· ∉ A)).card = (s.subtype (· ∉ A)).card := by
    have htotal := Finset.card_filter_add_card_filter_not (s := s) (· ∈ A)
    rw [Finset.filter_mem_eq_inter, hs2, hs4] at htotal
    simp only [Finset.card_subtype]
    have hbase : (base.filter (· ∉ A)).card = 2 := by decide
    omega
  obtain ⟨σin, hin⟩ := Equiv.Perm.exists_map_finset_eq
    (base.subtype (· ∈ A)) (s.subtype (· ∈ A)) hinside
  obtain ⟨σout, hout⟩ := Equiv.Perm.exists_map_finset_eq
    (base.subtype (· ∉ A)) (s.subtype (· ∉ A)) houtside
  let σ : Equiv.Perm (Fin 8) := σin.subtypeCongr σout
  have hpres (x : Fin 8) : σ x ∈ A ↔ x ∈ A := by
    by_cases hx : x ∈ A
    · have h : σ x ∈ A := by
        simpa only [σ, Equiv.Perm.subtypeCongr.left_apply σin σout hx] using
          (σin ⟨x,hx⟩).2
      simp [hx, h]
    · have h : σ x ∉ A := by
        simpa only [σ, Equiv.Perm.subtypeCongr.right_apply σin σout hx] using
          (σout ⟨x,hx⟩).2
      simp [hx, h]
  have hiff (x : Fin 8) : x ∈ base ↔ σ x ∈ s := by
    by_cases hx : x ∈ A
    · have hm := congrArg (fun t : Finset {x : Fin 8 // x ∈ A} =>
        σin ⟨x,hx⟩ ∈ t) hin
      have h : x ∈ base ↔ ((σin ⟨x,hx⟩ : {x // x ∈ A}) : Fin 8) ∈ s := by
        simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_subtype] using Iff.of_eq hm
      simpa only [σ, Equiv.Perm.subtypeCongr.left_apply σin σout hx] using h
    · have hm := congrArg (fun t : Finset {x : Fin 8 // x ∉ A} =>
        σout ⟨x,hx⟩ ∈ t) hout
      have h : x ∈ base ↔ ((σout ⟨x,hx⟩ : {x // x ∉ A}) : Fin 8) ∈ s := by
        simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_subtype] using Iff.of_eq hm
      simpa only [σ, Equiv.Perm.subtypeCongr.right_apply σin σout hx] using h
  refine ⟨σ, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact (hpres y).mpr hy
    · simp
  · change base.map σ.toEmbedding = s
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact (hiff y).mp hy
    · simp [base, hs4]


theorem exists_nonzero_anchor (g : Support → Field)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    ∃ s : Support, s.card = 4 ∧ g s = 1 := by
  classical
  by_contra hn
  push_neg at hn
  have hb : ∀ z : Field, z = 0 ∨ z = 1 := by
    intro z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hz (s : Support) (hs : s.card = 4) : g s = 0 :=
    (hb (g s)).resolve_right (hn s hs)
  have hc : contractionLinear g = 0 := by
    apply LinearMap.ext
    intro x
    funext t
    change (∑ i : Fin 8, if i ∈ t.1 then 0 else g (insert i t.1) * x i) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ t.1
    · simp [hi]
    · have hcard : (insert i t.1).card = 4 := by
        rw [Finset.card_insert_of_notMem hi, t.2]
      simp [hi, hz (insert i t.1) hcard]
  rw [hc] at heff
  rw [LinearMap.range_zero, finrank_bot] at heff
  omega

theorem exists_relabeling_to_anchor (g : Support → Field)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    ∃ σ : Equiv.Perm (Fin 8), rename g σ A = 1 ∧
      Module.finrank Field (LinearMap.range (contractionLinear (rename g σ))) = 8 := by
  obtain ⟨s, hs4, hsone⟩ := exists_nonzero_anchor g heff
  have hcard : A.card = s.card := by rw [hs4]; decide
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq A s hcard
  refine ⟨σ, ?_, ?_⟩
  · change g (A.map σ.toEmbedding) = 1
    rw [hσ]
    exact hsone
  · rw [global_contraction_rename_rank]
    exact heff


theorem normalized_global_rank12
    (mixed : ∀ (g : Support → Field), g A = 1 → g {0,1,4,5} = 1 →
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → g s = 0) →
      (pairing g).rank ≤ 10 →
      Module.finrank Field (LinearMap.range (contractionLinear g)) ≠ 8)
    (zero : ∀ (g : Support → Field), g A = 1 →
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → g s = 0) →
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 2 → g s = 0) →
      Module.finrank Field (LinearMap.range (contractionLinear g)) = 8 →
      12 ≤ (pairing g).rank)
    (g : Support → Field) (hA : g A = 1)
    (h3 : ∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → g s = 0)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    12 ≤ (pairing g).rank := by
  classical
  by_contra hn
  have hr : (pairing g).rank ≤ 11 := by omega
  by_cases h2 : ∀ s : Support, s.card = 4 → (s ∩ A).card = 2 → g s = 0
  · have hz := zero g hA h3 h2 heff
    omega
  · push_neg at h2
    obtain ⟨s, hs4, hs2, hsne⟩ := h2
    obtain ⟨σ, hσA, hσs⟩ := exists_block_permutation s hs4 hs2
    have hsone : g s = 1 := by
      have h : ∀ z : Field, z = 0 ∨ z = 1 := by
        intro z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (h (g s)).resolve_left hsne
    have hA' : rename g σ A = 1 := by
      change g (A.map σ.toEmbedding) = 1
      rw [hσA]
      exact hA
    have hAB' : rename g σ {0,1,4,5} = 1 := by
      change g (({0,1,4,5} : Support).map σ.toEmbedding) = 1
      rw [hσs]
      exact hsone
    have h3' : ∀ t : Support, t.card = 4 → (t ∩ A).card = 3 → rename g σ t = 0 := by
      intro t ht4 ht3
      change g (t.map σ.toEmbedding) = 0
      apply h3
      · simpa using ht4
      · have hi : ((t.map σ.toEmbedding) ∩ A).card = (t ∩ A).card := by
          calc
            _ = ((t.map σ.toEmbedding) ∩ (A.map σ.toEmbedding)).card := by rw [hσA]
            _ = ((t ∩ A).map σ.toEmbedding).card := by rw [Finset.map_inter]
            _ = (t ∩ A).card := by simp
        rw [hi]
        exact ht3
    have hr' : (pairing (rename g σ)).rank ≤ 11 := by
      rw [global_pairing_rename_rank]
      exact hr
    have heff' : Module.finrank Field
        (LinearMap.range (contractionLinear (rename g σ))) = 8 := by
      rw [global_contraction_rename_rank]
      exact heff
    have hr0 := P07NormalizedPairingRankElevenToTen (rename g σ) hA' hAB' h3' hr'
    exact (mixed (rename g σ) hA' hAB' h3' hr0) heff'

theorem global_pairing_rank_lower12
    (mixed : ∀ (g : Support → Field), g A = 1 → g {0,1,4,5} = 1 →
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → g s = 0) →
      (pairing g).rank ≤ 10 →
      Module.finrank Field (LinearMap.range (contractionLinear g)) ≠ 8)
    (zero : ∀ (g : Support → Field), g A = 1 →
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → g s = 0) →
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 2 → g s = 0) →
      Module.finrank Field (LinearMap.range (contractionLinear g)) = 8 →
      12 ≤ (pairing g).rank)
    (norm : ∀ (g : Support → Field), g A = 1 → normalize g A = 1 ∧
      (∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → normalize g s = 0))
    (normeff : ∀ (g : Support → Field),
      Module.finrank Field (LinearMap.range (contractionLinear g)) = 8 →
      Module.finrank Field (LinearMap.range (contractionLinear (normalize g))) = 8)
    (normrank : ∀ (g : Support → Field), (pairing (normalize g)).rank = (pairing g).rank)
    (g : Support → Field)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    12 ≤ (pairing g).rank := by
  obtain ⟨σ, hA, hσeff⟩ := exists_relabeling_to_anchor g heff
  obtain ⟨hA', h3'⟩ := norm (rename g σ) hA
  have heff' := normeff (rename g σ) hσeff
  have h := normalized_global_rank12 mixed zero (normalize (rename g σ)) hA' h3' heff'
  rw [normrank, global_pairing_rename_rank] at h
  exact h

end P07FourForm.Permutation

theorem solution : ∀ (g : Finset (Fin 8) → ZMod 2),
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8 →
    12 ≤ (P07FourForm.pairing g).rank := by
  intro g heff
  apply P07FourForm.Permutation.global_pairing_rank_lower12
    P07GeneralNormalizedRankTenNotEffectiveEight P07ZeroMixedEffectiveEightRankTwelve ?_ 
    P07ShearNormalizationPreservesEffectiveEight P07NormalizationPreservesPairingRank g heff
  intro h hh
  exact ⟨(P07FourFormShearNormalization h hh).1, (P07FourFormShearNormalization h hh).2.1⟩

#print axioms solution
