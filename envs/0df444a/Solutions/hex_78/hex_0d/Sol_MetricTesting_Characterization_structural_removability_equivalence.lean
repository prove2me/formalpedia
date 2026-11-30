-- Prove2me | solution 1 for MetricTesting.Characterization.structural_removability_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:50:44.953053+00:00
-- url     : https://prove2.me/submissions/78382bb9-ba70-4b7f-9646-4ad91effab21

import Theorems.hex_22.hex_f2.Thm_MetricTesting_Characterization_packing_distance_bound
import Theorems.hex_44.hex_32.Thm_MetricTesting_Characterization_completion_violation_bound
import Theorems.hex_ba.hex_13.Thm_MetricTesting_Characterization_deterministic_repair_inequality

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization.M310

open MetricTesting.Characterization

attribute [local instance] Classical.propDecidable Classical.decEq

lemma exists_valid_disc (F : LocalData) (hP : TargetsNonempty F) {n : ℕ} (hn : F.k ≤ n)
    (D : Array F.values n) :
    ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m := by
  obtain ⟨B, hB⟩ := hP n hn
  exact ⟨_, B, hB, rfl⟩

lemma minimumEdits_spec (F : LocalData) (hP : TargetsNonempty F) {n : ℕ} (hn : F.k ≤ n)
    (D : Array F.values n) :
    ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = minimumEdits F D := by
  unfold minimumEdits
  rw [dif_pos (exists_valid_disc F hP hn D)]
  exact Nat.find_spec (exists_valid_disc F hP hn D)

lemma exists_valid_cdisc (F : LocalData) (hP : TargetsNonempty F) {n : ℕ} (hn : F.k ≤ n)
    (A : PartialArray F.values n) :
    ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ specifiedDiscrepancy A B = m := by
  obtain ⟨B, hB⟩ := hP n hn
  exact ⟨_, B, hB, rfl⟩

lemma minimumCompletionEdits_le (F : LocalData) (hP : TargetsNonempty F) {n : ℕ}
    (hn : F.k ≤ n) (A : PartialArray F.values n) (B : Array F.values n) (hB : Valid F B) :
    minimumCompletionEdits F A ≤ specifiedDiscrepancy A B := by
  unfold minimumCompletionEdits
  rw [dif_pos (exists_valid_cdisc F hP hn A)]
  exact Nat.find_min' _ ⟨B, hB, rfl⟩

lemma specDisc_le_disc {Λ : Set NNReal} {n : ℕ} (A : PartialArray Λ n) (D B : Array Λ n)
    (hD : Completes A D) : specifiedDiscrepancy A B ≤ discrepancy D B := by
  unfold specifiedDiscrepancy discrepancy
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨v, hv, hne⟩ := he
  rw [hD e v hv]
  exact fun h => hne h.symm

lemma k_pos (F : LocalData) : 0 < F.k := lt_of_lt_of_le (by norm_num) F.arity

lemma n_sq_pos (F : LocalData) {n : ℕ} (hn : F.k ≤ n) : (0 : ℝ) < (n : ℝ) ^ 2 := by
  have : 0 < n := lt_of_lt_of_le (k_pos F) hn
  positivity

lemma completionDistance_le_repair (F : LocalData) (hP : TargetsNonempty F) {n : ℕ}
    (hn : F.k ≤ n) (A : PartialArray F.values n) (D : Array F.values n) (hD : Completes A D) :
    completionDistance F A ≤ repairDistance F D := by
  obtain ⟨B, hB, hBD⟩ := minimumEdits_spec F hP hn D
  have h1 : minimumCompletionEdits F A ≤ minimumEdits F D := by
    rw [← hBD]
    exact (minimumCompletionEdits_le F hP hn A B hB).trans (specDisc_le_disc A D B hD)
  unfold completionDistance repairDistance
  have h2 : (minimumCompletionEdits F A : ℝ) ≤ minimumEdits F D := by exact_mod_cast h1
  have := n_sq_pos F hn
  gcongr

lemma completionDistance_le_two (F : LocalData) (hP : TargetsNonempty F) {n : ℕ}
    (hn : F.k ≤ n) (A : PartialArray F.values n) : completionDistance F A ≤ 2 := by
  obtain ⟨B, hB⟩ := hP n hn
  have h1 := minimumCompletionEdits_le F hP hn A B hB
  have h2 : specifiedDiscrepancy A B ≤ Fintype.card (Edge n) := by
    unfold specifiedDiscrepancy
    exact Finset.card_le_univ _
  have h3 : Fintype.card (Edge n) ≤ n ^ 2 := by
    rw [Fintype.card_finset_len, Fintype.card_fin, Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = n ^ 2 := by ring
  have h4 : (minimumCompletionEdits F A : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast h1.trans (h2.trans h3)
  have hp := n_sq_pos F hn
  unfold completionDistance
  rw [div_le_iff₀ hp]
  linarith

lemma cm_nonempty (F : LocalData) (hP : TargetsNonempty F) {θ : ℝ} (hθ : 0 ≤ θ) :
    Set.Nonempty {x : ℝ | ∃ n : ℕ, F.k ≤ n ∧ ∃ A : PartialArray F.values n,
      LocallyConsistent F A ∧ (Holes A).card ≤ θ * (n : ℝ)^2 ∧
        x = completionDistance F A} := by
  obtain ⟨D, hD⟩ := hP F.k le_rfl
  refine ⟨_, F.k, le_rfl, fun e => some (D e), ?_, ?_, rfl⟩
  · intro f B hB
    have : B = restrictArray D f := by
      funext e
      exact (Option.some.inj (hB e)).symm
    rw [this]
    exact hD f
  · have : Holes (fun e : Edge F.k => (some (D e) : Option F.values)) = ∅ := by
      unfold Holes
      ext e
      simp
    rw [this]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

lemma cm_bdd (F : LocalData) (hP : TargetsNonempty F) (θ : ℝ) :
    BddAbove {x : ℝ | ∃ n : ℕ, F.k ≤ n ∧ ∃ A : PartialArray F.values n,
      LocallyConsistent F A ∧ (Holes A).card ≤ θ * (n : ℝ)^2 ∧
        x = completionDistance F A} := by
  refine ⟨2, ?_⟩
  rintro x ⟨n, hn, A, -, -, rfl⟩
  exact completionDistance_le_two F hP hn A

lemma cm_mono (F : LocalData) (hP : TargetsNonempty F) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁)
    (h : θ₁ ≤ θ₂) : completionModulus F θ₁ ≤ completionModulus F θ₂ := by
  unfold completionModulus
  apply csSup_le_csSup (cm_bdd F hP θ₂) (cm_nonempty F hP h0)
  rintro x ⟨n, hn, A, hA, hH, rfl⟩
  refine ⟨n, hn, A, hA, hH.trans ?_, rfl⟩
  have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith

lemma removal_le_viol (F : LocalData) (ε : ℝ) {n : ℕ} (hn : F.k ≤ n) (D : Array F.values n)
    (h : ε < repairDistance F D) :
    removalModulus F ε ≤ ENNReal.ofReal (violationDensity F D) := by
  unfold removalModulus
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le D (iInf_le_of_le h le_rfl)))

lemma packing_le_viol (F : LocalData) (α : ℝ) {n : ℕ} (hn : F.k ≤ n) (D : Array F.values n)
    (h : α * (n : ℝ)^2 ≤ (packingNumber F D : ℝ)) :
    packingModulus F α ≤ ENNReal.ofReal (violationDensity F D) := by
  unfold packingModulus
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le D (iInf_le_of_le h le_rfl)))

lemma choose_pos_real (F : LocalData) : (0 : ℝ) < (Nat.choose F.k 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos F.arity

lemma forward_stable (F : LocalData) (hP : TargetsNonempty F) (hR : Removable F) :
    CompletionStable F := by
  intro η hη
  set c : ℝ := (Nat.choose F.k 2 : ℝ) with hc
  have hcpos : 0 < c := choose_pos_real F
  have hρ := hR η hη
  obtain ⟨θ, hθ, hlt⟩ : ∃ θ : ℝ, 0 < θ ∧ ENNReal.ofReal (4 * c * θ) < removalModulus F η := by
    by_cases htop : removalModulus F η = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < (removalModulus F η).toReal := ENNReal.toReal_pos hρ.ne' htop
      refine ⟨(removalModulus F η).toReal / (8 * c), by positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
      have : 4 * c * ((removalModulus F η).toReal / (8 * c)) =
          (removalModulus F η).toReal / 2 := by field_simp; ring
      rw [this]
      linarith
  refine ⟨θ, hθ, ?_⟩
  unfold completionModulus
  apply csSup_le (cm_nonempty F hP hθ.le)
  rintro x ⟨n, hn, A, hA, hH, rfl⟩
  set D : Array F.values n := fun e => (A e).getD ⟨F.values_nonempty.some, F.values_nonempty.some_mem⟩
  have hD : Completes A D := by
    intro e v hv
    simp [D, hv]
  have hviol := completion_violation_bound F hP n hn A hA D hD θ hH
  have hrep : repairDistance F D ≤ η := by
    by_contra hcon
    push Not at hcon
    have h1 := removal_le_viol F η hn D hcon
    have h2 : ENNReal.ofReal (violationDensity F D) ≤ ENNReal.ofReal (4 * c * θ) :=
      ENNReal.ofReal_le_ofReal hviol
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  exact (completionDistance_le_repair F hP hn A D hD).trans hrep

lemma backward (F : LocalData) (hP : TargetsNonempty F) (hCS : CompletionStable F)
    (hPA : PackingAmplification F) : Removable F := by
  intro ε hε
  set c : ℝ := (Nat.choose F.k 2 : ℝ) with hc
  have hcpos : 0 < c := choose_pos_real F
  obtain ⟨θ₀, hθ₀, hΓ₀⟩ := hCS (ε / 3) (by positivity)
  set θ : ℝ := min θ₀ (ε / 3) with hθdef
  have hθpos : 0 < θ := lt_min hθ₀ (by positivity)
  have hθ3 : θ ≤ ε / 3 := min_le_right _ _
  set α : ℝ := θ / c with hα
  have hαpos : 0 < α := by positivity
  refine lt_of_lt_of_le (hPA α hαpos) ?_
  unfold removalModulus
  refine le_iInf fun n => le_iInf fun hn => le_iInf fun D => le_iInf fun hfar => ?_
  apply packing_le_viol F α hn D
  by_contra hcon
  push Not at hcon
  have hn2 := n_sq_pos F hn
  set ν : ℝ := (packingNumber F D : ℝ) with hν
  have hνnn : 0 ≤ ν := by positivity
  have hx : c * ν / (n : ℝ) ^ 2 < θ := by
    rw [div_lt_iff₀ hn2]
    calc c * ν < c * (α * (n : ℝ) ^ 2) := mul_lt_mul_of_pos_left hcon hcpos
      _ = θ * (n : ℝ) ^ 2 := by rw [hα]; field_simp
  have hx0 : 0 ≤ c * ν / (n : ℝ) ^ 2 := by positivity
  have h39 := deterministic_repair_inequality F hP n hn D
  have hmono := cm_mono F hP hx0 hx.le
  have hmono2 := cm_mono F hP hθpos.le (min_le_left θ₀ (ε / 3))
  have : 2 * c * ν / (n : ℝ) ^ 2 = 2 * (c * ν / (n : ℝ) ^ 2) := by ring
  rw [← hc, ← hν, this] at h39
  linarith

end MetricTesting.Characterization.M310

open MetricTesting.Characterization

theorem solution (F : LocalData) (hP : TargetsNonempty F) :
    Removable F ↔ CompletionStable F ∧ PackingAmplification F := by
  constructor
  · intro hR
    refine ⟨M310.forward_stable F hP hR, fun α hα => ?_⟩
    exact lt_of_lt_of_le (hR α hα) ((packing_distance_bound F hP).2 α hα)
  · rintro ⟨hCS, hPA⟩
    exact M310.backward F hP hCS hPA
