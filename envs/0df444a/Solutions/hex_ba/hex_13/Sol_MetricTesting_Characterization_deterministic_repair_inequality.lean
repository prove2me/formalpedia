-- Prove2me | solution 1 for MetricTesting.Characterization.deterministic_repair_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:50:25.201196+00:00
-- url     : https://prove2.me/submissions/d2272997-25f8-45f4-bc1a-212c9a22c16c

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization.M39

open MetricTesting.Characterization

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Edges inside a finite set `S` of labels number at most `C(|S|,2)`. -/
lemma card_edges_sub_le {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun e : Edge n => e.1 ⊆ S).card ≤ S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨he, e.2⟩
  · intro a _ b _ h
    exact Subtype.ext h

/-- An edge contained in the image of an embedding is the image of an edge. -/
lemma edge_of_sub_map {k n : ℕ} (f : Fin k ↪ Fin n) (e : Edge n)
    (he : e.1 ⊆ Finset.univ.map f) : ∃ e' : Edge k, edgeMap f e' = e := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter fun i => f i ∈ e.1
  have hs : s.map f = e.1 := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, s]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      have := he hx
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at this
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hx, rfl⟩
  have hc : s.card = 2 := by
    rw [← Finset.card_map f, hs]; exact e.2
  refine ⟨⟨s, hc⟩, ?_⟩
  apply Subtype.ext
  simp only [edgeMap]
  exact hs

lemma two_choose_le (n : ℕ) : (2 * (n.choose 2 : ℝ)) ≤ (n : ℝ) ^ 2 := by
  have := Nat.choose_le_pow_div (α := ℝ) 2 n
  norm_num [Nat.factorial] at this
  linarith

lemma minimumCompletionEdits_le_card (F : LocalData) {n : ℕ}
    (A : PartialArray F.values n) :
    minimumCompletionEdits F A ≤ n.choose 2 := by
  unfold minimumCompletionEdits
  split_ifs with h
  · obtain ⟨B, -, hB⟩ := Nat.find_spec h
    rw [← hB]
    unfold specifiedDiscrepancy
    calc _ ≤ (Finset.univ : Finset (Edge n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n.choose 2 := by
        rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]
  · exact Nat.zero_le _

lemma completionDistance_le_one (F : LocalData) {n : ℕ} (hn : 0 < n)
    (A : PartialArray F.values n) : completionDistance F A ≤ 1 := by
  unfold completionDistance
  have h1 : (minimumCompletionEdits F A : ℝ) ≤ n.choose 2 := by
    exact_mod_cast minimumCompletionEdits_le_card F A
  have h2 := two_choose_le n
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_one hn']
  linarith

lemma completionModulus_bdd (F : LocalData) (θ : ℝ) :
    BddAbove {x : ℝ | ∃ n : ℕ, F.k ≤ n ∧ ∃ A : PartialArray F.values n,
      LocallyConsistent F A ∧ (Holes A).card ≤ θ * (n : ℝ)^2 ∧
        x = completionDistance F A} := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, hn, A, -, -, rfl⟩
  exact completionDistance_le_one F (by have := F.arity; omega) A

end MetricTesting.Characterization.M39

open MetricTesting.Characterization MetricTesting.Characterization.M39

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (n : ℕ) (hn : F.k ≤ n) (D : Array F.values n) :
    repairDistance F D ≤
      completionModulus F ((Nat.choose F.k 2 : ℝ) * (packingNumber F D : ℝ) / (n : ℝ)^2) +
        2 * (Nat.choose F.k 2 : ℝ) * (packingNumber F D : ℝ) / (n : ℝ)^2 := by
  have hk2 := F.arity
  have hnpos : 0 < n := by omega
  -- a maximum packing
  have hmem := Finset.max'_mem
    (((Violations F D).powerset.filter EdgeDisjoint).image Finset.card)
    (by
      refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
      simp [EdgeDisjoint])
  have hpk : packingNumber F D = (((Violations F D).powerset.filter EdgeDisjoint).image
      Finset.card).max' (by
      refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
      simp [EdgeDisjoint]) := rfl
  rw [← hpk] at hmem
  obtain ⟨P, hPmem, hPcard⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter, Finset.mem_powerset] at hPmem
  obtain ⟨hPV, hPdis⟩ := hPmem
  have hmax : ∀ P' : Finset (Finset (Fin n)), P' ⊆ Violations F D → EdgeDisjoint P' →
      P'.card ≤ packingNumber F D := by
    intro P' h1 h2
    rw [hpk]
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨P', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩, rfl⟩
  -- the partial array
  let A : PartialArray F.values n := fun e =>
    if ∃ S ∈ P, e.1 ⊆ S then none else some (D e)
  have hA_none : ∀ e, A e = none ↔ ∃ S ∈ P, e.1 ⊆ S := by
    intro e; simp only [A]; split_ifs with h <;> simp [h]
  have hA_some : ∀ e v, A e = some v → v = D e := by
    intro e v h; simp only [A] at h; split_ifs at h with h'; simp at h; exact h.symm
  -- (i) holes
  have hHoles : ((Holes A).card : ℝ) ≤ (Nat.choose F.k 2 : ℝ) * (packingNumber F D : ℝ) := by
    have hsub : Holes A ⊆ P.biUnion (fun S => Finset.univ.filter fun e : Edge n => e.1 ⊆ S) := by
      intro e he
      simp only [Holes, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨S, hS, heS⟩ := (hA_none e).mp he
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨S, hS, heS⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ S ∈ P, (Finset.univ.filter fun e : Edge n => e.1 ⊆ S).card ≤
        ∑ _S ∈ P, F.k.choose 2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hSk : S.card = F.k := by
        have := hPV hS
        simp only [Violations, Finset.mem_filter] at this
        exact this.2.1
      rw [← hSk]; exact card_edges_sub_le S
    rw [Finset.sum_const, smul_eq_mul] at h2
    have : (Holes A).card ≤ F.k.choose 2 * packingNumber F D := by
      rw [← hPcard]; linarith [Nat.mul_comm P.card (F.k.choose 2)]
    exact_mod_cast this
  -- (ii) local consistency
  have hLC : LocallyConsistent F A := by
    intro f B hB
    have hspec : ∀ e : Edge F.k, ¬ ∃ S ∈ P, (edgeMap f e).1 ⊆ S := by
      intro e h
      have := (hA_none (edgeMap f e)).mpr h
      rw [hB e] at this; exact Option.some_ne_none _ this
    have hBD : B = restrictArray D f := by
      funext e; exact hA_some _ _ (hB e)
    by_contra hBn
    rw [hBD] at hBn
    set S' := Finset.univ.map f with hS'
    have hS'V : S' ∈ Violations F D := by
      simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [hS'], f, rfl, hBn⟩
    -- an edge of Fin k
    have he0 : ∃ e0 : Edge F.k, True := by
      refine ⟨⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, ?_⟩, trivial⟩
      rw [Finset.card_pair]; simp
    obtain ⟨e0, -⟩ := he0
    have hS'P : S' ∉ P := by
      intro hin
      apply hspec e0
      refine ⟨S', hin, ?_⟩
      simp only [edgeMap, hS']
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hdis : EdgeDisjoint (insert S' P) := by
      intro X hX Y hY hXY e ⟨heX, heY⟩
      rw [Finset.mem_insert] at hX hY
      have key : ∀ T ∈ P, e.1 ⊆ S' → e.1 ⊆ T → False := by
        intro T hT h1 h2
        obtain ⟨e', rfl⟩ := edge_of_sub_map f e h1
        exact hspec e' ⟨T, hT, h2⟩
      rcases hX with rfl | hX <;> rcases hY with rfl | hY
      · exact hXY rfl
      · exact key Y hY heX heY
      · exact key X hX heY heX
      · exact hPdis X hX Y hY hXY e ⟨heX, heY⟩
    have hc := hmax (insert S' P) (Finset.insert_subset hS'V hPV) hdis
    rw [Finset.card_insert_of_notMem hS'P, hPcard] at hc
    omega
  -- (iii) Γ bound
  have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set θ : ℝ := (Nat.choose F.k 2 : ℝ) * (packingNumber F D : ℝ) / (n : ℝ)^2 with hθ
  have hGam : completionDistance F A ≤ completionModulus F θ := by
    apply le_csSup (completionModulus_bdd F θ)
    refine ⟨n, hn, A, hLC, ?_, rfl⟩
    rw [hθ, div_mul_cancel₀ _ hnsq.ne']
    exact hHoles
  -- (iv) repair bound
  have hex : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ specifiedDiscrepancy A B = m := by
    obtain ⟨B, hB⟩ := hP n hn
    exact ⟨_, B, hB, rfl⟩
  have hmc : minimumCompletionEdits F A = Nat.find hex := by
    unfold minimumCompletionEdits; rw [dif_pos hex]
  obtain ⟨B, hBv, hBm⟩ := Nat.find_spec hex
  have hdisc : discrepancy D B ≤ specifiedDiscrepancy A B + (Holes A).card := by
    unfold discrepancy specifiedDiscrepancy
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Holes]
    cases hAe : A e with
    | none => right; rfl
    | some v =>
      left
      refine ⟨v, rfl, ?_⟩
      rw [hA_some e v hAe]; exact fun h => he h.symm
  have hme : minimumEdits F D ≤ discrepancy D B := by
    have hex2 : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
      ⟨_, B, hBv, rfl⟩
    unfold minimumEdits; rw [dif_pos hex2]
    exact Nat.find_min' hex2 ⟨B, hBv, rfl⟩
  have hfin : (minimumEdits F D : ℝ) ≤ (minimumCompletionEdits F A : ℝ) + (Holes A).card := by
    rw [hmc, ← hBm]; exact_mod_cast hme.trans hdisc
  unfold repairDistance
  have hcd : completionDistance F A = 2 * (minimumCompletionEdits F A : ℝ) / (n : ℝ)^2 := rfl
  calc 2 * (minimumEdits F D : ℝ) / (n : ℝ)^2
      ≤ 2 * ((minimumCompletionEdits F A : ℝ) + (Nat.choose F.k 2 : ℝ) * (packingNumber F D : ℝ))
          / (n : ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ hnsq.le
        linarith
    _ = completionDistance F A + 2 * (Nat.choose F.k 2 : ℝ) * (packingNumber F D : ℝ) / (n : ℝ)^2 := by
        rw [hcd]; ring
    _ ≤ _ := by linarith
