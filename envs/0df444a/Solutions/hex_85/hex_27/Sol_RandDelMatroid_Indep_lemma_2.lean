-- Prove2me | solution 1 for RandDelMatroid.Indep.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:39:46.073483+00:00
-- url     : https://prove2.me/submissions/5ef7419b-5b09-455b-9248-19ebf3a4198b

import Mathlib
import Definitions.hex_58.hex_df.Def_RandDelMatroid_Indep_Regular
import Definitions.hex_83.hex_03.Def_RandDelMatroid_Indep_Sums


open RandDelMatroid.Indep

namespace RandDelLemma2

theorem decomp {β : Type} (F Q : Set β → Prop) (hQ : ∀ D, Q D → D.Nonempty)
    (hsub : ∀ X Y, F X → F Y → Y ⊆ X → F (X \ Y))
    (hex : ∀ X, X.Finite → F X → X.Nonempty → ∃ D ⊆ X, Q D ∧ F D) :
    ∀ (n : ℕ) (X : Set β), X.Finite → X.ncard = n → F X →
      ∃ 𝒞 : Set (Set β), (∀ D ∈ 𝒞, Q D) ∧ 𝒞.PairwiseDisjoint id ∧ X = ⋃₀ 𝒞 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX hn hF
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨D, hDX, hQD, hFD⟩ := hex X hX hF hne
  have hss : X \ D ⊂ X := LE.le.sdiff_ssubset_of_nonempty hDX (hQ D hQD)
  have hlt : (X \ D).ncard < n := hn ▸ Set.ncard_lt_ncard hss hX
  obtain ⟨𝒞, h1, h2, h3⟩ := ih _ hlt (X \ D) (hX.sdiff) rfl (hsub X D hF hFD hDX)
  refine ⟨insert D 𝒞, ?_, ?_, ?_⟩
  · intro E hE
    rcases hE with rfl | hE
    · exact hQD
    · exact h1 E hE
  · refine h2.insert ?_
    intro j hj _
    have : j ⊆ X \ D := h3 ▸ Set.subset_sUnion_of_mem hj
    exact (Set.disjoint_sdiff_right).mono_right this
  · rw [Set.sUnion_insert, ← h3, Set.union_sdiff_cancel hDX]

lemma zmod2_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

lemma add_self_zero {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = a; revert a; decide

section binary
variable {β : Type} {n : ℕ} (v : β → (Fin n → ZMod 2)) (U : Finset β)

/-- Column sum of `X` over `U`. -/
noncomputable def σ (X : Set β) : Fin n → ZMod 2 := by
  classical exact ∑ e ∈ U.filter (· ∈ X), v e

lemma σ_symmDiff (A B : Set β) : σ v U (symmDiff A B) = σ v U A + σ v U B := by
  classical
  simp only [σ, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    simp [Set.mem_symmDiff, hA, hB, add_self_zero]

lemma coe_filter_eq (X : Set β) (hX : X ⊆ (U : Set β)) :
    ((by classical exact U.filter (· ∈ X) : Finset β) : Set β) = X := by
  classical
  ext e; simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩

lemma circuit_σ (M : Matroid β) (hU : (U : Set β) = M.E)
    (hv : ∀ S : Set β, S ⊆ M.E → (M.Indep S ↔ LinearIndepOn (ZMod 2) v S))
    (C : Set β) (hC : M.IsCircuit C) : σ v U C = 0 := by
  classical
  have hCU : C ⊆ (U : Set β) := hU ▸ hC.subset_ground
  set s : Finset β := U.filter (· ∈ C) with hs_def
  have hs : (s : Set β) = C := coe_filter_eq U C hCU
  have hdep : ¬ LinearIndepOn (ZMod 2) v (s : Set β) := by
    rw [hs, ← hv C hC.subset_ground]; exact hC.dep.1
  obtain ⟨f, hf, i, hi, hfi⟩ := not_linearIndepOn_finset_iff.1 hdep
  have hall : ∀ j ∈ s, f j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj, hfj⟩ := hcon
    set T : Finset β := s.filter (fun k => f k ≠ 0)
    have hTC : (T : Set β) ⊂ C := by
      rw [← hs]
      refine ⟨by intro x hx; exact (Finset.mem_filter.1 hx).1, fun h => ?_⟩
      have := Finset.mem_filter.1 (h hj)
      exact this.2 hfj
    have hTi : LinearIndepOn (ZMod 2) v (T : Set β) :=
      (hv _ (hTC.1.trans hC.subset_ground)).1 (hC.ssubset_indep hTC)
    have hsumT : ∑ k ∈ T, f k • v k = 0 := by
      rw [Finset.sum_filter_of_ne]; · exact hf
      intro x _ hx h0; exact hx (by rw [h0, zero_smul])
    exact linearIndepOn_finset_iff.1 hTi f hsumT i (Finset.mem_filter.2 ⟨hi, hfi⟩) |> hfi
  have : σ v U C = ∑ k ∈ s, f k • v k := by
    simp only [σ]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [zmod2_ne_zero _ (hall k hk), one_smul]
  rw [this, hf]

lemma σ_sUnion (𝒞 : Set (Set β)) (h𝒞 : 𝒞.Finite) :
    (∀ D ∈ 𝒞, σ v U D = 0) → 𝒞.PairwiseDisjoint id → σ v U (⋃₀ 𝒞) = 0 := by
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty => intro _ _; simp [σ]
  | @insert D 𝒞 hD _ ih =>
    intro h0 hpd
    have hdis : Disjoint D (⋃₀ 𝒞) := Set.disjoint_sUnion_right.2 fun t ht =>
      hpd (Set.mem_insert _ _) (Set.mem_insert_of_mem _ ht) (fun h => hD (h ▸ ht))
    rw [Set.sUnion_insert, show D ∪ ⋃₀ 𝒞 = symmDiff D (⋃₀ 𝒞) from hdis.symmDiff_eq_sup.symm, σ_symmDiff,
      h0 D (Set.mem_insert _ _), ih (fun E hE => h0 E (Set.mem_insert_of_mem _ hE))
      (hpd.subset (Set.subset_insert _ _)), add_zero]

lemma cycle_iff (M : Matroid β) (hU : (U : Set β) = M.E)
    (hv : ∀ S : Set β, S ⊆ M.E → (M.Indep S ↔ LinearIndepOn (ZMod 2) v S))
    (X : Set β) : IsCycle M X ↔ X ⊆ M.E ∧ σ v U X = 0 := by
  classical
  constructor
  · rintro ⟨𝒞, h1, h2, rfl⟩
    have hsub : ∀ D ∈ 𝒞, D ⊆ M.E := fun D hD => (h1 D hD).subset_ground
    have hfin : 𝒞.Finite :=
      (hU ▸ U.finite_toSet : M.E.Finite).finite_subsets.subset fun D hD => hsub D hD
    exact ⟨Set.sUnion_subset hsub,
      σ_sUnion v U 𝒞 hfin (fun D hD => circuit_σ v U M hU hv D (h1 D hD)) h2⟩
  · rintro ⟨hXE, hX0⟩
    have hfin : X.Finite := (hU ▸ U.finite_toSet : M.E.Finite).subset hXE
    exact decomp (fun Y => Y ⊆ M.E ∧ σ v U Y = 0) M.IsCircuit
      (fun D hD => hD.nonempty)
      (fun Y Z hY hZ hZY => ⟨Set.sdiff_subset.trans hY.1, by
        rw [← symmDiff_of_ge hZY, σ_symmDiff, hY.2, hZ.2, add_zero]⟩)
      (fun Y _ hY hne => by
        have hdep : M.Dep Y := by
          refine ⟨fun hind => ?_, hY.1⟩
          have hli := (hv Y hY.1).1 hind
          rw [← coe_filter_eq U Y (hU ▸ hY.1)] at hli
          obtain ⟨e, he⟩ := hne
          have := linearIndepOn_finset_iff.1 hli (fun _ => 1)
            (by simpa [σ] using hY.2) e
            (by rw [Finset.mem_filter]; exact ⟨(hU ▸ hY.1) he, he⟩)
          exact one_ne_zero this
        obtain ⟨D, hDY, hD⟩ := hdep.exists_isCircuit_subset
        exact ⟨D, hDY, hD, hD.subset_ground, circuit_σ v U M hU hv D hD⟩)
      _ X hfin rfl ⟨hXE, hX0⟩

lemma cycle_symmDiff (M : Matroid β) (hU : (U : Set β) = M.E)
    (hv : ∀ S : Set β, S ⊆ M.E → (M.Indep S ↔ LinearIndepOn (ZMod 2) v S))
    (A B : Set β) (hA : IsCycle M A) (hB : IsCycle M B) : IsCycle M (symmDiff A B) := by
  rw [cycle_iff v U M hU hv] at hA hB ⊢
  refine ⟨fun e he => ?_, by rw [σ_symmDiff, hA.2, hB.2, add_zero]⟩
  rcases (Set.mem_symmDiff.1 he) with h | h
  · exact hA.1 h.1
  · exact hB.1 h.1

end binary

lemma binary_cycle_symmDiff {β : Type} (M : Matroid β) [M.Finite] (h : IsBinary M)
    (A B : Set β) (hA : IsCycle M A) (hB : IsCycle M B) : IsCycle M (symmDiff A B) := by
  obtain ⟨n, v, hv⟩ := h
  exact cycle_symmDiff v M.ground_finite.toFinset M (Set.Finite.coe_toFinset _) hv A B hA hB

lemma cycle_subset {β : Type} (M : Matroid β) (A : Set β) (hA : IsCycle M A) : A ⊆ M.E := by
  obtain ⟨𝒞, h1, _, rfl⟩ := hA
  exact Set.sUnion_subset fun D hD => (h1 D hD).subset_ground

end RandDelLemma2

open RandDelLemma2

theorem solution {β : Type} (M₁ M₂ N : Matroid β) [M₁.Finite] [M₂.Finite]
    (h₁ : IsBinary M₁) (h₂ : IsBinary M₂) (hN : IsSum M₁ M₂ N) (C₁ C₂ : Set β)
    (hC₁ : IsCycle M₁ C₁) (hC₂ : IsCycle M₂ C₂)
    (hS : C₁ ∩ (M₁.E ∩ M₂.E) = C₂ ∩ (M₁.E ∩ M₂.E)) :
    IsCycle N (symmDiff C₁ C₂) := by
  set S := M₁.E ∩ M₂.E
  let P : Set β → Prop := fun X => ∃ D₁ D₂ : Set β, IsCycle M₁ D₁ ∧ IsCycle M₂ D₂ ∧
    D₁ ∩ S = D₂ ∩ S ∧ X = symmDiff D₁ D₂
  have hfinU : (M₁.E ∪ M₂.E).Finite := M₁.ground_finite.union M₂.ground_finite
  have hPsub : ∀ X, P X → X ⊆ M₁.E ∪ M₂.E := by
    rintro X ⟨D₁, D₂, hD₁, hD₂, -, rfl⟩ e he
    rcases Set.mem_symmDiff.1 he with h | h
    · exact Or.inl (cycle_subset M₁ D₁ hD₁ h.1)
    · exact Or.inr (cycle_subset M₂ D₂ hD₂ h.1)
  obtain ⟨𝒞, h1, h2, h3⟩ := decomp P N.IsCircuit (fun D hD => hD.nonempty)
    (by
      rintro X Y ⟨C₁, C₂, hC₁, hC₂, hS₁, rfl⟩ ⟨D₁, D₂, hD₁, hD₂, hS₂, rfl⟩ hYX
      refine ⟨symmDiff C₁ D₁, symmDiff C₂ D₂, binary_cycle_symmDiff M₁ h₁ _ _ hC₁ hD₁,
        binary_cycle_symmDiff M₂ h₂ _ _ hC₂ hD₂, ?_, ?_⟩
      · ext e
        have h1 := congrArg (e ∈ ·) hS₁
        have h2 := congrArg (e ∈ ·) hS₂
        simp only [Set.mem_inter_iff, Set.mem_symmDiff, eq_iff_iff] at h1 h2 ⊢
        tauto
      · rw [← symmDiff_of_ge hYX, symmDiff_symmDiff_symmDiff_comm])
    (by
      intro X hX hPX hne
      let s : Set (Set β) := {Y | Y ⊆ X ∧ Y.Nonempty ∧ P Y}
      have hs : s.Finite := hX.finite_subsets.subset fun Y hY => hY.1
      obtain ⟨Y, hYX, hYmin⟩ := hs.exists_le_minimal (show X ∈ s from ⟨le_rfl, hne, hPX⟩)
      refine ⟨Y, hYX, (hN.2 Y).2 ⟨⟨hYmin.1.2.1, hYmin.1.2.2⟩, ?_⟩, hYmin.1.2.2⟩
      rintro Z ⟨hZne, hZP⟩ hZY
      exact hYmin.2 ⟨hZY.trans hYmin.1.1, hZne, hZP⟩ hZY)
    _ (symmDiff C₁ C₂) (hfinU.subset (hPsub _ ⟨C₁, C₂, hC₁, hC₂, hS, rfl⟩)) rfl
    ⟨C₁, C₂, hC₁, hC₂, hS, rfl⟩
  exact ⟨𝒞, h1, h2, h3⟩
