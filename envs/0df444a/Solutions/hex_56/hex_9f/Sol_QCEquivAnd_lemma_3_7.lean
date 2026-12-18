-- Prove2me | solution 1 for QCEquivAnd.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:29:22.751242+00:00
-- url     : https://prove2.me/submissions/694481ed-f33c-4345-b3b0-31a2b48e91cd

import Mathlib
import Definitions.hex_4a.hex_3d.Def_QCEquivAnd_Restriction

open QCEquivAnd
open Finset

namespace L37

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma moeb_inner2 (U S : Finset ι) (hUS : U ⊆ S) :
    ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card) =
      if U = S then 1 else 0 := by
  have himg : S.powerset.filter (fun T => U ⊆ T) = (S \ U).powerset.image (fun W => S \ W) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hTS, hUT⟩
      refine ⟨S \ T, sdiff_subset_sdiff le_rfl hUT, ?_⟩
      exact Finset.sdiff_sdiff_eq_self hTS
    · rintro ⟨W, hW, rfl⟩
      refine ⟨sdiff_subset, ?_⟩
      intro i hi
      rw [mem_sdiff]
      refine ⟨hUS hi, fun hiW => ?_⟩
      have := hW hiW
      rw [mem_sdiff] at this
      exact this.2 hi
  have hinj : Set.InjOn (fun W => S \ W) ((S \ U).powerset : Set (Finset ι)) := by
    intro W hW W' hW' h
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hW hW'
    have hWS : W ⊆ S := hW.trans sdiff_subset
    have hW'S : W' ⊆ S := hW'.trans sdiff_subset
    have h2 := congrArg (fun X => S \ X) h
    simp only at h2
    rwa [Finset.sdiff_sdiff_eq_self hWS, Finset.sdiff_sdiff_eq_self hW'S] at h2
  rw [himg, sum_image hinj]
  have hcard : ∀ W ∈ (S \ U).powerset, (-1 : ℝ) ^ (S.card - (S \ W).card) = (-1 : ℝ) ^ W.card := by
    intro W hW
    rw [mem_powerset] at hW
    have hWS : W ⊆ S := hW.trans sdiff_subset
    rw [card_sdiff_of_subset hWS]
    congr 1
    have := card_le_card hWS
    omega
  rw [sum_congr rfl hcard]
  have h := Finset.sum_powerset_neg_one_pow_card (x := S \ U)
  have h' : ∑ m ∈ (S \ U).powerset, (-1 : ℝ) ^ m.card = if S \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at this
    simpa using this
  rw [h']
  have hiff : (S \ U = ∅) ↔ (U = S) := by
    rw [sdiff_eq_empty_iff_subset]
    constructor
    · intro hSU; exact subset_antisymm hUS hSU
    · rintro rfl; exact le_rfl
  by_cases hc : U = S
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

lemma eval_indicator (P : MLPoly ι) (T : Finset ι) :
    P.eval (indicator T) = ∑ U ∈ T.powerset, P U := by
  unfold MLPoly.eval
  have hprod : ∀ U : Finset ι, ∏ i ∈ U, bit (indicator T i) = if U ⊆ T then 1 else 0 := by
    intro U
    simp only [bit, indicator, decide_eq_true_eq]
    rw [Finset.prod_boole]
    congr 1
  simp only [hprod, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext U
  simp

/-- Uniqueness of the multilinear representation: `toPoly` inverts evaluation. -/
lemma toPoly_eval_inv (P : MLPoly ι) : toPoly P.eval = P := by
  funext S
  unfold toPoly
  simp only [eval_indicator, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := S.powerset) (s' := fun U => S.powerset.filter (fun T => U ⊆ T))]
  · simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun U hU => by rw [moeb_inner2 U S (mem_powerset.mp hU)])]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' S.powerset S]
    simp
  · intro T U
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hTS, hUT⟩; exact ⟨⟨hTS, hUT⟩, hUT.trans hTS⟩
    · rintro ⟨⟨hTS, hUT⟩, -⟩; exact ⟨hTS, hUT⟩

/-- The variables fixed to `1`. -/
def onesOf (ρ : Restriction ι) : Finset ι := univ.filter fun i => ρ i = some true

/-- The restricted polynomial: monomials are grouped by their free part. -/
noncomputable def restrictPoly (ρ : Restriction ι) (Q : MLPoly ι) : MLPoly ι := fun S =>
  ∑ T ∈ univ.filter (fun T => T ∩ ρ.free = S ∧ T \ ρ.free ⊆ onesOf ρ), Q T

lemma eval_restrict (ρ : Restriction ι) (Q : MLPoly ι) (x : Cube ι) :
    restrictFn ρ Q.eval x = (restrictPoly ρ Q).eval x := by
  unfold restrictFn MLPoly.eval restrictPoly
  have hfill : ∀ T : Finset ι, ∏ i ∈ T, bit (ρ.fill x i) =
      (if T \ ρ.free ⊆ onesOf ρ then 1 else 0) * ∏ i ∈ T ∩ ρ.free, bit (x i) := by
    intro T
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => i ∈ ρ.free), Finset.filter_mem_eq_inter,
      mul_comm]
    congr 1
    · have hpt : ∏ i ∈ T.filter (fun i => i ∉ ρ.free), bit (ρ.fill x i) =
          ∏ i ∈ T.filter (fun i => i ∉ ρ.free), (if i ∈ onesOf ρ then (1 : ℝ) else 0) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mem_filter] at hi
        have hni : ρ i ≠ none := by
          intro h; apply hi.2; simp [Restriction.free, h]
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hni
        simp only [Restriction.fill, hb, Option.getD_some, bit, onesOf, mem_filter, mem_univ,
          true_and]
        cases b <;> simp
      rw [hpt, Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · intro h i hi
        rw [mem_sdiff] at hi
        exact h i (mem_filter.mpr hi)
      · intro h i hi
        rw [mem_filter] at hi
        exact h (mem_sdiff.mpr hi)
    · apply Finset.prod_congr rfl
      intro i hi
      have hfr : ρ i = none := by
        have := (mem_inter.mp hi).2
        simpa [Restriction.free] using this
      simp [Restriction.fill, hfr]
  simp only [hfill]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm' (t' := univ.filter (fun T => T \ ρ.free ⊆ onesOf ρ))
    (s' := fun T => {T ∩ ρ.free})]
  · apply Finset.sum_congr rfl
    intro T _
    rw [Finset.sum_singleton]
  · intro S T
    simp only [mem_univ, mem_filter, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩

lemma restrict_eq (ρ : Restriction ι) (Q : MLPoly ι) : Q.restrict ρ = restrictPoly ρ Q := by
  unfold MLPoly.restrict
  rw [show restrictFn ρ Q.eval = (restrictPoly ρ Q).eval from funext (eval_restrict ρ Q),
    toPoly_eval_inv]

end general

lemma sum_choose_le (n d : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Iic d, n.choose k ≤ n ^ (2 * d) := by
  have h1 : ∀ k ∈ Iic d, n.choose k ≤ n ^ d := by
    intro k hk
    rw [mem_Iic] at hk
    exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right (by omega) hk)
  calc ∑ k ∈ Iic d, n.choose k ≤ ∑ k ∈ Iic d, n ^ d := Finset.sum_le_sum h1
    _ = (d + 1) * n ^ d := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]
    _ ≤ n ^ d * n ^ d := by
        apply Nat.mul_le_mul_right
        calc d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
          _ ≤ n ^ d := Nat.pow_le_pow_left hn d
    _ = n ^ (2 * d) := by rw [← pow_add]; ring_nf

end L37

open L37 in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ Q : MLPoly (Fin n), Q ≠ 0 →
      ∃ (d : ℕ) (D : Finset (Restriction (Fin n))),
        IsSemiAdaptiveTree d D ∧ IsMaxDegTree Q D ∧
        c * (Real.logb 2 (Q.spar : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro n hn Q hQ
  set 𝒜 := Q.support with h𝒜
  have hmem𝒜 : ∀ S, S ∈ 𝒜 ↔ Q S ≠ 0 := by
    intro S; simp [h𝒜, MLPoly.support]
  have h𝒜ne : 𝒜.Nonempty := by
    obtain ⟨S, hS⟩ : ∃ S, Q S ≠ 0 := by
      by_contra h
      push_neg at h
      exact hQ (funext h)
    exact ⟨S, (hmem𝒜 S).mpr hS⟩
  have hsh_ne : 𝒜.shatterer.Nonempty := ⟨∅, mem_shatterer.mpr (shatters_empty.mpr h𝒜ne)⟩
  obtain ⟨V, hVsh, hVcard⟩ := Finset.exists_mem_eq_sup _ hsh_ne Finset.card
  have hV : 𝒜.Shatters V := mem_shatterer.mp hVsh
  have hex : ∀ A, A ⊆ V → ∃ S ∈ 𝒜.filter (fun u => V ∩ u = A),
      ∀ S' ∈ 𝒜.filter (fun u => V ∩ u = A), S.card ≤ S'.card := by
    intro A hA
    obtain ⟨u, hu, huA⟩ := hV hA
    exact Finset.exists_min_image _ Finset.card ⟨u, mem_filter.mpr ⟨hu, huA⟩⟩
  choose! sel hsel hselmin using hex
  set ρ : Finset (Fin n) → Restriction (Fin n) := fun A i =>
    if i ∈ V then starAssign A i else some (decide (i ∈ sel A)) with hρ
  have hfree : ∀ A, A ⊆ V → (ρ A).free = A := by
    intro A hA
    ext i
    simp only [Restriction.free, mem_filter, mem_univ, true_and, hρ, starAssign]
    by_cases hiV : i ∈ V
    · by_cases hiA : i ∈ A <;> simp [hiV, hiA]
    · have hiA : i ∉ A := fun h => hiV (hA h)
      simp [hiV, hiA]
  have hstar : ∀ A B, A ⊆ V → B ⊆ V → (∀ i ∈ V, starAssign B i = starAssign A i) → B = A := by
    intro A B hA hB h
    ext i
    by_cases hiV : i ∈ V
    · have := h i hiV
      simp only [starAssign] at this
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp_all
    · exact ⟨fun hi => absurd (hB hi) hiV, fun hi => absurd (hA hi) hiV⟩
  refine ⟨V.card, V.powerset.image ρ, ⟨?_, V, rfl, ?_, ?_⟩, ?_, ?_⟩
  · -- `2^d` leaves
    rw [card_image_of_injOn, card_powerset]
    intro A hA B hB h
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hA hB
    have := congrArg Restriction.free h
    rwa [hfree A hA, hfree B hB] at this
  · -- variables outside `V` are fixed
    intro σ hσ i hi
    obtain ⟨A, -, rfl⟩ := mem_image.mp hσ
    show (if i ∈ V then starAssign A i else some (decide (i ∈ sel A))) ≠ none
    rw [if_neg hi]
    exact Option.some_ne_none _
  · -- every star pattern on `V` occurs exactly once
    intro A hA
    refine ⟨ρ A, ⟨mem_image_of_mem _ (mem_powerset.mpr hA), fun i hi => by simp [hρ, hi]⟩, ?_⟩
    rintro σ ⟨hσ, hσV⟩
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hσ
    rw [mem_powerset] at hB
    congr 1
    apply hstar A B hA hB
    intro i hi
    have := hσV i hi
    simpa [hρ, hi] using this
  · -- every leaf is a max-degree restriction
    intro σ hσ
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hσ
    rw [mem_powerset] at hA
    unfold IsMaxDegree
    rw [restrict_eq, hfree A hA]
    have hselA := hsel A hA
    rw [mem_filter] at hselA
    obtain ⟨hsel𝒜, hselV⟩ := hselA
    have hAsel : A ⊆ sel A := by
      intro i hi; rw [← hselV] at hi; exact (mem_inter.mp hi).2
    -- the coefficient of `x^A` is `Q (sel A) ≠ 0`
    have hcoef : restrictPoly (ρ A) Q A = Q (sel A) := by
      unfold restrictPoly
      rw [hfree A hA]
      apply Finset.sum_eq_single (sel A)
      · intro T hT hTne
        rw [mem_filter] at hT
        obtain ⟨-, hTA, hTsub1⟩ := hT
        have hTcond : ∀ i ∈ T, i ∉ A → ρ A i = some true := by
          intro i hiT hiA
          have := hTsub1 (mem_sdiff.mpr ⟨hiT, hiA⟩)
          simpa [onesOf] using this
        by_contra hQT
        apply hTne
        have hT𝒜 : T ∈ 𝒜 := (hmem𝒜 T).mpr hQT
        have hAT : A ⊆ T := by rw [← hTA]; exact inter_subset_left
        have hcond' : ∀ i ∈ T, i ∉ A → i ∉ V ∧ i ∈ sel A := by
          intro i hiT hiA
          have h1 := hTcond i hiT hiA
          by_cases hiV : i ∈ V
          · simp [hρ, hiV, starAssign, hiA] at h1
          · simp only [hρ, hiV, if_false, Option.some.injEq, decide_eq_true_eq] at h1
            exact ⟨hiV, h1⟩
        have hTV : V ∩ T = A := by
          ext i
          simp only [mem_inter]
          constructor
          · rintro ⟨hiV, hiT⟩
            by_contra hiA
            exact (hcond' i hiT hiA).1 hiV
          · intro hiA; exact ⟨hA hiA, hAT hiA⟩
        have hTsub : T ⊆ sel A := by
          intro i hiT
          by_cases hiA : i ∈ A
          · exact hAsel hiA
          · exact (hcond' i hiT hiA).2
        have hle := hselmin A hA T (mem_filter.mpr ⟨hT𝒜, hTV⟩)
        exact eq_of_subset_of_card_le hTsub hle
      · intro hnot
        exfalso
        apply hnot
        rw [mem_filter]
        refine ⟨mem_univ _, ?_, ?_⟩
        · exact inter_eq_right.mpr hAsel
        · intro i hi'
          rw [mem_sdiff] at hi'
          obtain ⟨hi, hiA⟩ := hi'
          have hiV : i ∉ V := by
            intro hiV
            apply hiA
            rw [← hselV]
            exact mem_inter.mpr ⟨hiV, hi⟩
          simp [onesOf, hρ, hiV, hi]
    apply le_antisymm
    · apply Finset.sup_le
      intro S hS
      simp only [MLPoly.support, mem_filter, mem_univ, true_and] at hS
      apply card_le_card
      by_contra hSA
      apply hS
      unfold restrictPoly
      apply Finset.sum_eq_zero
      intro T hT
      exfalso
      rw [mem_filter, hfree A hA] at hT
      apply hSA
      rw [← hT.2.1]
      exact inter_subset_right
    · apply Finset.le_sup (f := Finset.card)
      simp only [MLPoly.support, mem_filter, mem_univ, true_and]
      rw [hcoef]
      exact (hmem𝒜 _).mp hsel𝒜
  · -- the depth bound
    have hspar : Q.spar ≤ n ^ (2 * V.card) := by
      have h1 : Q.spar ≤ 𝒜.shatterer.card := card_le_card_shatterer 𝒜
      have h2 := card_shatterer_le_sum_vcDim (𝒜 := 𝒜)
      have h3 : 𝒜.vcDim = V.card := hVcard
      rw [h3, Fintype.card_fin] at h2
      exact h1.trans (h2.trans (sum_choose_le n V.card hn))
    have hspar1 : 1 ≤ Q.spar := by
      unfold MLPoly.spar
      rw [← h𝒜]
      exact h𝒜ne.card_pos
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hlogn : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn1
    have hlog : Real.logb 2 (Q.spar : ℝ) ≤ 2 * V.card * Real.logb 2 (n : ℝ) := by
      have h1 : (Q.spar : ℝ) ≤ (n : ℝ) ^ (2 * V.card) := by exact_mod_cast hspar
      have h2 : (0 : ℝ) < Q.spar := by exact_mod_cast hspar1
      calc Real.logb 2 (Q.spar : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ (2 * V.card)) :=
            Real.logb_le_logb_of_le (by norm_num) h2 h1
        _ = 2 * V.card * Real.logb 2 (n : ℝ) := by
            rw [Real.logb_pow]; push_cast; ring
    have hdiv : Real.logb 2 (Q.spar : ℝ) / Real.logb 2 (n : ℝ) ≤ 2 * V.card := by
      rw [div_le_iff₀ hlogn]; linarith
    linarith
