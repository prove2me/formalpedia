-- Prove2me | solution 1 for UnionShapley.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T09:19:50.204017+00:00
-- url     : https://prove2.me/submissions/b603a66f-5d17-48cb-a323-ae0d317d77eb

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 11, all three unique extensions. -/
theorem _root_.solution (ψ : PlayerValue) (hψ : IsConsistentSemivalue ψ) :
    ExistsUniqueValue (fun φ => IsSumExtension φ ψ ∧ IsGroupWeakConsistentSemivalue φ) ∧
    ExistsUniqueValue (fun φ => IsMergeExtension φ ψ ∧ IsGroupWeakConsistentSemivalue φ) ∧
    ExistsUniqueValue (fun φ => IsSequentialExtension φ ψ ∧ IsGroupWeakConsistentSemivalue φ) := by
  have hdiv_res : ∀ (M T : Finset ℕ) (v : Game), T ⊆ M →
      dividend (restrictGame M v) T = dividend v T := by
    intro M T v hTM
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUM : U ⊆ M := (Finset.mem_powerset.mp hU).trans hTM
    simp [Finset.inter_eq_left.mpr hUM]
  have hpow0 : ∀ (A : Finset ℕ), A.Nonempty → ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
    intro A hA
    obtain ⟨a, ha⟩ := hA
    have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
    have hnot : a ∉ A.erase a := Finset.notMem_erase a A
    rw [hAeq, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun R hR => ?_
        have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
        rw [Finset.card_insert_of_notMem haR, pow_succ]
        ring
      · intro R₁ hR₁ R₂ hR₂ hEq
        have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
        have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rw [Finset.mem_image] at hR2
      obtain ⟨R', _, rfl⟩ := hR2
      exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
  have hmob : ∀ (v : Game) (Q : Finset ℕ),
      ∑ T ∈ Q.powerset, dividend v T = v Q := by
    intro v Q
    unfold dividend
    have hswap : ∑ T ∈ Q.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U =
        ∑ U ∈ Q.powerset, (∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * v U := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUT => ⟨hUT.trans hT, hUT⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_eq_single Q]
    · have hfilt : Q.powerset.filter (fun T => Q ⊆ T) = {Q} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
      rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    · intro U hUQ hne
      have hUsub : U ⊆ Q := Finset.mem_powerset.mp hUQ
      have hne' : (Q \ U).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hne (Finset.Subset.antisymm hUsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      have hbij : ∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
          ∑ R ∈ (Q \ U).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl U)
        · intro T₁ hT₁ T₂ hT₂ hEq
          rw [Finset.mem_filter] at hT₁ hT₂
          calc T₁ = (T₁ \ U) ∪ U := (Finset.sdiff_union_of_subset hT₁.2).symm
            _ = (T₂ \ U) ∪ U := by rw [hEq]
            _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨R ∪ U, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hUsub, Finset.subset_union_right⟩
          · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hR Finset.sdiff_disjoint)
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2]
      rw [hbij, hpow0 (Q \ U) hne', zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl Q)) h
  have hdiv_unam : ∀ (A T : Finset ℕ), A.Nonempty →
      dividend (unanimity A) T = if T = A then 1 else 0 := by
    intro A T hA
    unfold dividend unanimity; dsimp only
    by_cases hAT : A ⊆ T
    · have hfilt : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * (if A.Nonempty ∧ A ⊆ U then 1 else 0) =
          ∑ U ∈ T.powerset.filter (fun U => A ⊆ U), (-1 : ℝ) ^ (T.card - U.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hAU : A ⊆ U <;> simp [hA, hAU]
      rw [hfilt]
      by_cases hEq : T = A
      · subst hEq
        have hf1 : T.powerset.filter (fun U => T ⊆ U) = {T} := by
          ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
        rw [if_pos rfl, hf1, Finset.sum_singleton, Nat.sub_self, pow_zero]
      · rw [if_neg hEq]
        have hne : (T \ A).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hEq (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hAT)
        have hbij : ∑ U ∈ T.powerset.filter (fun U => A ⊆ U), (-1 : ℝ) ^ (T.card - U.card) =
            ∑ R ∈ (T \ A).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun U _ => T \ U) ?_ ?_ ?_ ?_
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff (Finset.Subset.refl T) hU.2
          · intro U₁ hU₁ U₂ hU₂ hEq'
            rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
            calc U₁ = T \ (T \ U₁) := (Finset.sdiff_sdiff_eq_self hU₁.1).symm
              _ = T \ (T \ U₂) := by rw [hEq']
              _ = U₂ := Finset.sdiff_sdiff_eq_self hU₂.1
          · intro R hR
            rw [Finset.mem_powerset] at hR
            refine ⟨T \ R, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.sdiff_subset, fun a ha => Finset.mem_sdiff.mpr ⟨hAT ha, fun haR => (Finset.mem_sdiff.mp (hR haR)).2 ha⟩⟩
            · exact Finset.sdiff_sdiff_eq_self (hR.trans Finset.sdiff_subset)
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.1]
        rw [hbij, hpow0 (T \ A) hne]
    · have hne : T ≠ A := fun h => hAT (h ▸ Finset.Subset.refl A)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hnot : ¬ A ⊆ U := fun h => hAT (h.trans hUT)
      simp [hnot]
  obtain ⟨hsemi, hnullout⟩ := hψ
  have hmp_not_mem : ∀ (N : Finset ℕ), mergedPlayer N ∉ N := by
    intro N h
    have hle : mergedPlayer N ≤ N.sup id := Finset.le_sup (f := id) h
    unfold mergedPlayer at hle
    omega
  have hpsi_unam_nout : ∀ (k : ℕ) (M A : Finset ℕ) (i : ℕ),
      (M \ A).card = k → A ⊆ M → i ∈ A →
      ψ M (unanimity A) i = ψ A (unanimity A) i := by
    intro k
    induction k with
    | zero =>
      intro M A i hk hAM _
      have hEq : M = A := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)) hAM
      subst hEq; rfl
    | succ k ih =>
      intro M A i hk hAM hiA
      have hne : (M \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      rw [Finset.mem_sdiff] at hj
      have hnull : IsNullPlayer M (unanimity A) j := by
        refine ⟨hj.1, fun U _ => ?_⟩
        unfold unanimity; dsimp only
        have hiff : A ⊆ insert j U ↔ A ⊆ U := by
          constructor
          · intro h x hx
            rcases Finset.mem_insert.mp (h hx) with rfl | hxU
            · exact absurd hx hj.2
            · exact hxU
          · intro h x hx; exact Finset.mem_insert_of_mem (h hx)
        simp [hiff]
      have hi_mem : i ∈ M.erase j := Finset.mem_erase.mpr ⟨fun hEq => hj.2 (hEq ▸ hiA), hAM hiA⟩
      have hstep := hnullout M (unanimity A) i j hnull hi_mem
      rw [hstep, ← ψ.is_local (M.erase j) (unanimity A) i]
      have hAsub : A ⊆ M.erase j := Finset.subset_erase.mpr ⟨hAM, hj.2⟩
      have hcard : ((M.erase j) \ A).card = k := by
        have hEq : (M.erase j) \ A = (M \ A).erase j := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hj), hk]; omega
      exact ih (M.erase j) A i hcard hAsub hiA
  let p₁ : ℕ → ℝ := fun t => ψ (Finset.range t) (unanimity (Finset.range t)) 0
  have hp1_rep : PlayerDividendRepresentation ψ p₁ := by
    intro N v i hiN
    obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := hsemi N ⟨i, hiN⟩
    have hdiff_mob : ∀ T ∈ N.powerset.filter (fun T => i ∈ T),
        v T - v (T.erase i) = ∑ A ∈ T.powerset.filter (fun A => i ∈ A), dividend v A := by
      intro T hT
      have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
      rw [← hmob v T, ← hmob v (T.erase i)]
      have hsub : (T.erase i).powerset ⊆ T.powerset := Finset.powerset_mono.mpr (Finset.erase_subset i T)
      have hsd : T.powerset \ (T.erase i).powerset = T.powerset.filter (fun A => i ∈ A) := by
        ext A; simp only [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_filter]
        constructor
        · rintro ⟨hAT, hnot⟩
          refine ⟨hAT, ?_⟩
          by_contra hiA
          exact hnot (Finset.subset_erase.mpr ⟨hAT, hiA⟩)
        · rintro ⟨hAT, hiA⟩
          exact ⟨hAT, fun h => Finset.notMem_erase i T (h hiA)⟩
      rw [← Finset.sum_sdiff hsub, hsd]; ring
    have hswap : ψ N v i =
        ∑ A ∈ N.powerset.filter (fun A => i ∈ A),
          (∑ T ∈ N.powerset.filter (fun T => A ⊆ T), β T.card) * dividend v A := by
      rw [hβ_eq v i hiN]
      have h1 : ∀ T ∈ N.powerset.filter (fun T => i ∈ T),
          β T.card * (v T - v (T.erase i)) =
          ∑ A ∈ T.powerset.filter (fun A => i ∈ A), β T.card * dividend v A := by
        intro T hT
        rw [hdiff_mob T hT, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      calc ∑ T ∈ N.powerset.filter (fun T => i ∈ T), ∑ A ∈ T.powerset.filter (fun A => i ∈ A), β T.card * dividend v A
          = ∑ T ∈ N.powerset, ∑ A ∈ N.powerset, if i ∈ T ∧ i ∈ A ∧ A ⊆ T then β T.card * dividend v A else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [Finset.mem_powerset] at hT
            by_cases hiT : i ∈ T
            · rw [if_pos hiT, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨fun ⟨hAT, hiA⟩ => ⟨hAT.trans hT, hiT, hiA, hAT⟩, fun ⟨_, _, hiA, hAT⟩ => ⟨hAT, hiA⟩⟩
            · rw [if_neg hiT]; symm; refine Finset.sum_eq_zero fun A _ => by simp [hiT]
        _ = ∑ A ∈ N.powerset, ∑ T ∈ N.powerset, if i ∈ T ∧ i ∈ A ∧ A ⊆ T then β T.card * dividend v A else 0 :=
            Finset.sum_comm
        _ = ∑ A ∈ N.powerset.filter (fun A => i ∈ A), (∑ T ∈ N.powerset.filter (fun T => A ⊆ T), β T.card) * dividend v A := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hiA : i ∈ A
            · rw [if_pos hiA, Finset.sum_mul, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨fun ⟨hTN, _, _, hAT⟩ => ⟨hTN, hAT⟩, fun ⟨hTN, hAT⟩ => ⟨hTN, hAT hiA, hiA, hAT⟩⟩
            · rw [if_neg hiA]; refine Finset.sum_eq_zero fun T _ => by simp [hiA]
    rw [hswap]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    have hcoeff : ∑ T ∈ N.powerset.filter (fun T => A ⊆ T), β T.card = ψ N (unanimity A) i := by
      rw [hβ_eq (unanimity A) i hiN]
      have hsub : N.powerset.filter (fun T => A ⊆ T) ⊆ N.powerset.filter (fun T => i ∈ T) := by
        intro T hT; rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, hT.2 hA.2⟩
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_filter] at hT
        have hnot : ¬ A ⊆ T.erase i := fun h => Finset.notMem_erase i T (h hA.2)
        have hAne : A.Nonempty := ⟨i, hA.2⟩
        simp [unanimity, hAne, hT.2, hnot]
      · intro T hT hnot
        rw [Finset.mem_filter] at hT
        have hnotAT : ¬ A ⊆ T := fun h => hnot (Finset.mem_filter.mpr ⟨hT.1, h⟩)
        have hnotATe : ¬ A ⊆ T.erase i := fun h => hnotAT (h.trans (Finset.erase_subset i T))
        simp [unanimity, hnotAT, hnotATe]
    have hp1_eq : ψ N (unanimity A) i = p₁ A.card := by
      rw [hpsi_unam_nout (N \ A).card N A i rfl hA.1 hA.2]
      let B : Finset ℕ := Finset.range A.card
      let M : Finset ℕ := A ∪ B
      have h0B : 0 ∈ B := Finset.mem_range.mpr (Finset.card_pos.mpr ⟨i, hA.2⟩)
      have hAM : A ⊆ M := Finset.subset_union_left
      have hBM : B ⊆ M := Finset.subset_union_right
      rw [← hpsi_unam_nout (M \ A).card M A i rfl hAM hA.2]
      dsimp [p₁]
      rw [← hpsi_unam_nout (M \ B).card M B 0 rfl hBM h0B]
      obtain ⟨βM, _, _, hβM⟩ := hsemi M ⟨i, hAM hA.2⟩
      have hsum_unam : ∀ (X : Finset ℕ) (x : ℕ), X ⊆ M → x ∈ X →
          ψ M (unanimity X) x = ∑ R ∈ (M \ X).powerset, βM (R.card + X.card) := by
        intro X x hXM hxX
        rw [hβM (unanimity X) x (hXM hxX)]
        have hsub : M.powerset.filter (fun T => X ⊆ T) ⊆ M.powerset.filter (fun T => x ∈ T) := by
          intro T hT; rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, hT.2 hxX⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_bij (fun T _ => T \ X) ?_ ?_ ?_ ?_
          · intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT
            exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl X))
          · intro T₁ hT₁ T₂ hT₂ hEq
            rw [Finset.mem_filter] at hT₁ hT₂
            calc T₁ = (T₁ \ X) ∪ X := (Finset.sdiff_union_of_subset hT₁.2).symm
              _ = (T₂ \ X) ∪ X := by rw [hEq]
              _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
          · intro R hR; rw [Finset.mem_powerset] at hR
            refine ⟨R ∪ X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (hR.trans Finset.sdiff_subset) hXM), Finset.subset_union_right⟩,
                    Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hR Finset.sdiff_disjoint)⟩
          · intro T hT; rw [Finset.mem_filter] at hT
            have hnot : ¬ X ⊆ T.erase x := fun h => Finset.notMem_erase x T (h hxX)
            have hXne : X.Nonempty := ⟨x, hxX⟩
            have hcard : (T \ X).card + X.card = T.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2]; have := Finset.card_le_card hT.2; omega
            simp [unanimity, hXne, hT.2, hnot, hcard]
        · intro T hT hnot; rw [Finset.mem_filter] at hT
          have hnotXT : ¬ X ⊆ T := fun h => hnot (Finset.mem_filter.mpr ⟨hT.1, h⟩)
          have hnotXTe : ¬ X ⊆ T.erase x := fun h => hnotXT (h.trans (Finset.erase_subset x T))
          simp [unanimity, hnotXT, hnotXTe]
      rw [hsum_unam A i hAM hA.2, hsum_unam B 0 hBM h0B]
      have hcardAB : A.card = B.card := (Finset.card_range A.card).symm
      have hcard_sd : (M \ A).card = (M \ B).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAM, Finset.card_sdiff, Finset.inter_eq_left.mpr hBM, hcardAB]
      let e := Finset.equivOfCardEq hcard_sd
      refine Finset.sum_bij (fun R hR => R.attach.image (fun x => (e ⟨x.1, Finset.mem_powerset.mp hR x.2⟩).1)) ?_ ?_ ?_ ?_
      · intro R hR; rw [Finset.mem_powerset]
        intro y hy; rw [Finset.mem_image] at hy
        obtain ⟨x, _, rfl⟩ := hy; exact (e ⟨x.1, Finset.mem_powerset.mp hR x.2⟩).2
      · intro R₁ hR₁ R₂ hR₂ hEq
        ext a; constructor
        · intro ha₁
          have hmem : (e ⟨a, Finset.mem_powerset.mp hR₁ ha₁⟩).1 ∈ R₂.attach.image (fun x => (e ⟨x.1, Finset.mem_powerset.mp hR₂ x.2⟩).1) := by
            rw [← hEq]; exact Finset.mem_image.mpr ⟨⟨a, ha₁⟩, Finset.mem_attach _ _, rfl⟩
          rw [Finset.mem_image] at hmem
          obtain ⟨⟨b, hb₂⟩, _, hbEq⟩ := hmem
          have heq' : (⟨b, Finset.mem_powerset.mp hR₂ hb₂⟩ : {x // x ∈ M \ A}) = ⟨a, Finset.mem_powerset.mp hR₁ ha₁⟩ :=
            e.injective (Subtype.ext hbEq)
          have : b = a := congrArg Subtype.val heq'
          exact this ▸ hb₂
        · intro ha₂
          have hmem : (e ⟨a, Finset.mem_powerset.mp hR₂ ha₂⟩).1 ∈ R₁.attach.image (fun x => (e ⟨x.1, Finset.mem_powerset.mp hR₁ x.2⟩).1) := by
            rw [hEq]; exact Finset.mem_image.mpr ⟨⟨a, ha₂⟩, Finset.mem_attach _ _, rfl⟩
          rw [Finset.mem_image] at hmem
          obtain ⟨⟨b, hb₁⟩, _, hbEq⟩ := hmem
          have heq' : (⟨b, Finset.mem_powerset.mp hR₁ hb₁⟩ : {x // x ∈ M \ A}) = ⟨a, Finset.mem_powerset.mp hR₂ ha₂⟩ :=
            e.injective (Subtype.ext hbEq)
          have : b = a := congrArg Subtype.val heq'
          exact this ▸ hb₁
      · intro U hU
        let R := U.attach.image (fun y => (e.symm ⟨y.1, Finset.mem_powerset.mp hU y.2⟩).1)
        have hR : R ∈ (M \ A).powerset := by
          rw [Finset.mem_powerset]; intro x hx; rw [Finset.mem_image] at hx
          obtain ⟨y, _, rfl⟩ := hx; exact (e.symm ⟨y.1, Finset.mem_powerset.mp hU y.2⟩).2
        refine ⟨R, hR, ?_⟩
        ext y; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨x, hxR, rfl⟩
          rw [Finset.mem_image] at hxR
          obtain ⟨⟨z, hzU⟩, _, rfl⟩ := hxR
          simpa using hzU
        · intro hyU
          refine ⟨(e.symm ⟨y, Finset.mem_powerset.mp hU hyU⟩).1, ?_, by simp⟩
          exact Finset.mem_image.mpr ⟨⟨y, hyU⟩, Finset.mem_attach _ _, rfl⟩
      · intro R hR
        have hcardR : (R.attach.image (fun x => (e ⟨x.1, Finset.mem_powerset.mp hR x.2⟩).1)).card = R.card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
          dsimp only at hEq
          have h1 : (⟨a, Finset.mem_powerset.mp hR ha⟩ : {x // x ∈ M \ A}) = ⟨b, Finset.mem_powerset.mp hR hb⟩ :=
            e.injective (Subtype.ext hEq)
          have h2 : a = b := congrArg Subtype.val h1
          exact Subtype.ext h2
        rw [hcardR, hcardAB]
    rw [hcoeff, hp1_eq]
  have hp1_1 : p₁ 1 = 1 := by
    dsimp [p₁]
    obtain ⟨β, _, hβ_sum, hβ_eq⟩ := hsemi {0} (Finset.singleton_nonempty 0)
    rw [hβ_eq (unanimity {0}) 0 (Finset.mem_singleton_self 0)]
    simp only [Finset.card_singleton, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at hβ_sum
    have hfilt : ({0} : Finset ℕ).powerset.filter (fun T => 0 ∈ T) = {{0}} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 (Finset.singleton_subset_iff.mpr h2), fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.mem_singleton_self 0⟩⟩
    rw [hfilt, Finset.sum_singleton]
    simp [unanimity, hβ_sum]
  have hp1_nn : ∀ t, 1 ≤ t → 0 ≤ p₁ t := by
    intro t ht
    dsimp [p₁]
    obtain ⟨β, hβ_nn, _, hβ_eq⟩ := hsemi (Finset.range t) ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [hβ_eq (unanimity (Finset.range t)) 0 (Finset.mem_range.mpr (by omega))]
    refine Finset.sum_nonneg fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨0, hT.2⟩
    have hTle : T.card ≤ (Finset.range t).card := Finset.card_le_card hT.1
    refine mul_nonneg (hβ_nn T.card hTpos hTle) ?_
    unfold unanimity; dsimp only
    by_cases h1 : (Finset.range t).Nonempty ∧ Finset.range t ⊆ T
    · have h2 : ¬ ((Finset.range t).Nonempty ∧ Finset.range t ⊆ T.erase 0) := fun ⟨_, h⟩ => Finset.notMem_erase 0 T (h (Finset.mem_range.mpr (by omega)))
      rw [if_pos h1, if_neg h2]; norm_num
    · have h2 : ¬ ((Finset.range t).Nonempty ∧ Finset.range t ⊆ T.erase 0) := fun ⟨hne, hs⟩ => h1 ⟨hne, hs.trans (Finset.erase_subset 0 T)⟩
      rw [if_neg h1, if_neg h2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Sum extension
    let φ_sum : GroupValue := GroupValue.ofFormula fun N v S => ∑ i ∈ S, ψ N v i
    refine ⟨φ_sum, ⟨?_, ?_⟩, ?_⟩
    · intro N v S _ _
      unfold φ_sum GroupValue.ofFormula; dsimp only
      refine Finset.sum_congr rfl fun i _ => (ψ.is_local N v i).symm
    · refine ⟨fun t q => (q : ℝ) * p₁ t, ⟨by simp [hp1_1], fun t q hq1 hqt => mul_nonneg (Nat.cast_nonneg _) (hp1_nn t (by omega))⟩, ?_⟩
      intro N v S hSN hSne
      unfold φ_sum GroupValue.ofFormula; dsimp only
      have h1 : ∀ i ∈ S, ψ N (restrictGame N v) i =
          ∑ T ∈ N.powerset.filter (fun T => i ∈ T), p₁ T.card * dividend v T := by
        intro i hi
        rw [← ψ.is_local N v i, hp1_rep N v i (hSN hi)]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ T ∈ N.powerset,
          (∑ i ∈ S, if i ∈ T then p₁ T.card * dividend v T else 0) =
          if (S ∩ T).Nonempty then ((S ∩ T).card : ℝ) * p₁ T.card * dividend v T else 0 := by
        intro T _
        rw [← Finset.sum_filter]
        have hfilt : S.filter (fun i => i ∈ T) = S ∩ T := by ext i; simp [Finset.mem_inter]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        by_cases hST : (S ∩ T).Nonempty
        · rw [if_pos hST]; ring
        · rw [if_neg hST, Finset.not_nonempty_iff_eq_empty.mp hST]; simp
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    · intro φ ⟨hsum, _⟩ N v S hSN hSne
      rw [hsum N v S hSN hSne]
      unfold φ_sum GroupValue.ofFormula; dsimp only
      refine Finset.sum_congr rfl fun i _ => ψ.is_local N v i
  · -- Part 2: Merge extension
    let φ_merge : GroupValue := GroupValue.ofFormula fun N v S =>
      ψ (mergeCarrier N S) (mergedGame N S v) (mergedPlayer N)
    have hmg_res : ∀ (N S : Finset ℕ) (v : Game), S ⊆ N →
        restrictGame (mergeCarrier N S) (mergedGame N S (restrictGame N v)) =
        restrictGame (mergeCarrier N S) (mergedGame N S v) := by
      intro N S v hSN
      simp only [restrictGame, mergedGame, Game.mk.injEq]
      funext U
      have hsub : unmergeCoalition N S (U ∩ mergeCarrier N S) ⊆ N := by
        intro x hx
        unfold unmergeCoalition at hx
        split_ifs at hx with hmp
        · rcases Finset.mem_union.mp hx with hxE | hxS
          · have hxMC := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hxE)).2
            rcases Finset.mem_insert.mp hxMC with hEq | hxNS
            · exact absurd hEq (Finset.mem_erase.mp hxE).1
            · exact (Finset.mem_sdiff.mp hxNS).1
          · exact hSN hxS
        · have hxMC := (Finset.mem_inter.mp hx).2
          rcases Finset.mem_insert.mp hxMC with hEq | hxNS
          · exact absurd (hEq ▸ hx) hmp
          · exact (Finset.mem_sdiff.mp hxNS).1
      rw [Finset.inter_eq_left.mpr hsub]
    have hmerge_ext : IsMergeExtension φ_merge ψ := by
      intro N v S hSN _
      unfold φ_merge GroupValue.ofFormula; dsimp only
      rw [ψ.is_local, hmg_res N S v hSN, ← ψ.is_local]
    refine ⟨φ_merge, ⟨hmerge_ext, ?_⟩, ?_⟩
    · refine ⟨fun t q => p₁ (t - q + 1), ⟨by simp [hp1_1], fun t q hq1 hqt => hp1_nn (t - q + 1) (by omega)⟩, ?_⟩
      intro N v S hSN hSne
      rw [hmerge_ext N v S hSN hSne]
      have hmpN : mergedPlayer N ∉ N := hmp_not_mem N
      have hpsi_lin : ∀ (M : Finset ℕ) (i : ℕ), i ∈ M →
          ∀ (w₁ w₂ : Game) (c : ℝ),
            ψ M (addGame w₁ w₂) i = ψ M w₁ i + ψ M w₂ i ∧
            ψ M (smulGame c w₁) i = c * ψ M w₁ i := by
        intro M i hiM w₁ w₂ c
        rw [hp1_rep M (addGame w₁ w₂) i hiM, hp1_rep M w₁ i hiM, hp1_rep M w₂ i hiM, hp1_rep M (smulGame c w₁) i hiM]
        constructor
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          have : dividend (addGame w₁ w₂) T = dividend w₁ T + dividend w₂ T := by
            unfold dividend addGame; dsimp only; simp_rw [mul_add, Finset.sum_add_distrib]
          rw [this]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          have : dividend (smulGame c w₁) T = c * dividend w₁ T := by
            unfold dividend smulGame; dsimp only; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun U _ => by ring
          rw [this]; ring
      let linGame : Finset (Finset ℕ) → Game := fun F =>
        ⟨fun Q => ∑ T ∈ F, dividend v T * unanimity T Q, by simp [unanimity, Finset.nonempty_iff_ne_empty]⟩
      have hzero : ψ (mergeCarrier N S) (mergedGame N S zeroGame) (mergedPlayer N) = 0 := by
        have hEq : mergedGame N S zeroGame = smulGame 0 (mergedGame N S zeroGame) := by
          simp [mergedGame, zeroGame, smulGame]
        have hz := (hpsi_lin (mergeCarrier N S) (mergedPlayer N) (Finset.mem_insert_self _ _) (mergedGame N S zeroGame) zeroGame 0).2
        rw [← hEq, zero_mul] at hz; exact hz
      have hphi_lin : ∀ F : Finset (Finset ℕ),
          ψ (mergeCarrier N S) (mergedGame N S (linGame F)) (mergedPlayer N) =
          ∑ T ∈ F, ψ (mergeCarrier N S) (mergedGame N S (unanimity T)) (mergedPlayer N) * dividend v T := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          have : linGame ∅ = zeroGame := by simp [linGame, zeroGame]
          rw [this, hzero, Finset.sum_empty]
        | insert a F ha ih =>
          have hEq : mergedGame N S (linGame (insert a F)) =
              addGame (smulGame (dividend v a) (mergedGame N S (unanimity a))) (mergedGame N S (linGame F)) := by
            simp only [mergedGame, linGame, addGame, smulGame, Game.mk.injEq]
            funext Q; rw [Finset.sum_insert ha]
          rw [hEq,
              (hpsi_lin (mergeCarrier N S) (mergedPlayer N) (Finset.mem_insert_self _ _) _ _ 1).1,
              (hpsi_lin (mergeCarrier N S) (mergedPlayer N) (Finset.mem_insert_self _ _) _ zeroGame (dividend v a)).2,
              ih, Finset.sum_insert ha]
          ring
      have hres_eq : restrictGame N v = restrictGame N (linGame (N.powerset.filter Finset.Nonempty)) := by
        simp only [restrictGame, linGame, Game.mk.injEq]
        funext Q
        have hQN : Q ∩ N ⊆ N := Finset.inter_subset_right
        calc v (Q ∩ N) = ∑ T ∈ (Q ∩ N).powerset, dividend v T := (hmob v (Q ∩ N)).symm
          _ = ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * unanimity T (Q ∩ N) := by
            unfold unanimity; dsimp only
            have hsub : (Q ∩ N).powerset.filter Finset.Nonempty ⊆ N.powerset.filter Finset.Nonempty := by
              intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
              exact ⟨hT.1.trans hQN, hT.2⟩
            rw [← Finset.sum_subset (Finset.filter_subset Finset.Nonempty (Q ∩ N).powerset)]
            · calc ∑ T ∈ (Q ∩ N).powerset.filter Finset.Nonempty, dividend v T
                  = ∑ T ∈ (Q ∩ N).powerset.filter Finset.Nonempty, dividend v T * (if T.Nonempty ∧ T ⊆ Q ∩ N then 1 else 0) := by
                    refine Finset.sum_congr rfl fun T hT => ?_
                    rw [Finset.mem_filter, Finset.mem_powerset] at hT
                    simp [hT.1, hT.2]
                _ = ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * (if T.Nonempty ∧ T ⊆ Q ∩ N then 1 else 0) := by
                    refine Finset.sum_subset hsub fun T hT hnot => ?_
                    rw [Finset.mem_filter, Finset.mem_powerset] at hT
                    have hnotQ : ¬ T ⊆ Q ∩ N := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hT.2⟩)
                    simp [hnotQ]
            · intro T hT hnot
              have : T = ∅ := by
                by_contra hne
                exact hnot (Finset.mem_filter.mpr ⟨hT, Finset.nonempty_iff_ne_empty.mpr hne⟩)
              subst this; simp [dividend, v.empty_worth]
      have hstep1 : ψ (mergeCarrier N S) (mergedGame N S v) (mergedPlayer N) =
          ∑ T ∈ N.powerset.filter Finset.Nonempty,
            ψ (mergeCarrier N S) (mergedGame N S (unanimity T)) (mergedPlayer N) * dividend v T := by
        rw [ψ.is_local, ← hmg_res N S v hSN, hres_eq, hmg_res N S _ hSN, ← ψ.is_local, hphi_lin]
      rw [hstep1]
      have hunam : ∀ T ∈ N.powerset.filter Finset.Nonempty,
          ψ (mergeCarrier N S) (mergedGame N S (unanimity T)) (mergedPlayer N) =
          if (S ∩ T).Nonempty then p₁ (T.card - (S ∩ T).card + 1) else 0 := by
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        obtain ⟨hTN, hTne⟩ := hT
        by_cases hST : (S ∩ T).Nonempty
        · rw [if_pos hST]
          let T' : Finset ℕ := insert (mergedPlayer N) (T \ S)
          have hT'sub : T' ⊆ mergeCarrier N S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_sdiff] at hx'
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hTN hx'.1, hx'.2⟩)
          have hT'ne : T'.Nonempty := Finset.insert_nonempty _ _
          have hresT : restrictGame (mergeCarrier N S) (mergedGame N S (unanimity T)) =
              restrictGame (mergeCarrier N S) (unanimity T') := by
            simp only [restrictGame, mergedGame, unanimity, Game.mk.injEq]
            funext U
            have hiff : T ⊆ unmergeCoalition N S (U ∩ mergeCarrier N S) ↔ T' ⊆ U ∩ mergeCarrier N S := by
              constructor
              · intro h x hx
                have hmpU : mergedPlayer N ∈ U ∩ mergeCarrier N S := by
                  by_contra hnot
                  obtain ⟨s, hs⟩ := hST
                  rw [Finset.mem_inter] at hs
                  have hsU := h hs.2
                  unfold unmergeCoalition at hsU; rw [if_neg hnot] at hsU
                  have hsMC := (Finset.mem_inter.mp hsU).2
                  rcases Finset.mem_insert.mp hsMC with hEq | hsNS
                  · exact hmpN (hEq ▸ hSN hs.1)
                  · exact (Finset.mem_sdiff.mp hsNS).2 hs.1
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hmpU
                · rw [Finset.mem_sdiff] at hx'
                  have hxU := h hx'.1
                  unfold unmergeCoalition at hxU; rw [if_pos hmpU, Finset.mem_union] at hxU
                  rcases hxU with hxE | hxS
                  · exact Finset.mem_of_mem_erase hxE
                  · exact absurd hxS hx'.2
              · intro h x hxT
                have hmpU : mergedPlayer N ∈ U ∩ mergeCarrier N S := h (Finset.mem_insert_self _ _)
                unfold unmergeCoalition; rw [if_pos hmpU, Finset.mem_union]
                by_cases hxS : x ∈ S
                · exact Or.inr hxS
                · left
                  have hxU : x ∈ U ∩ mergeCarrier N S := h (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩))
                  exact Finset.mem_erase.mpr ⟨fun hEq => hmpN (hEq ▸ hTN hxT), hxU⟩
            simp [hTne, hT'ne, hiff]
          rw [ψ.is_local, hresT, ← ψ.is_local, hp1_rep (mergeCarrier N S) (unanimity T') (mergedPlayer N) (Finset.mem_insert_self _ _)]
          rw [Finset.sum_eq_single T']
          · rw [hdiv_unam T' T' hT'ne, if_pos rfl, mul_one]
            have hnot : mergedPlayer N ∉ T \ S := fun h => hmpN (hTN (Finset.mem_sdiff.mp h).1)
            have hcard : T'.card = T.card - (S ∩ T).card + 1 := by
              dsimp [T']
              rw [Finset.card_insert_of_notMem hnot, Finset.card_sdiff]
            rw [hcard]
          · intro A _ hAne; rw [hdiv_unam T' A hT'ne, if_neg hAne, mul_zero]
          · intro h; exfalso; apply h
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hT'sub, Finset.mem_insert_self _ _⟩
        · rw [if_neg hST]
          have hresT : restrictGame (mergeCarrier N S) (mergedGame N S (unanimity T)) =
              restrictGame (mergeCarrier N S) (unanimity T) := by
            simp only [restrictGame, mergedGame, unanimity, Game.mk.injEq]
            funext U
            have hiff : T ⊆ unmergeCoalition N S (U ∩ mergeCarrier N S) ↔ T ⊆ U ∩ mergeCarrier N S := by
              constructor
              · intro h x hxT
                have hxU := h hxT
                have hxnotS : x ∉ S := fun hxS => hST ⟨x, Finset.mem_inter.mpr ⟨hxS, hxT⟩⟩
                unfold unmergeCoalition at hxU
                split_ifs at hxU with hmpU
                · rcases Finset.mem_union.mp hxU with hxE | hxS
                  · exact Finset.mem_of_mem_erase hxE
                  · exact absurd hxS hxnotS
                · exact hxU
              · intro h x hxT
                have hxU := h hxT
                unfold unmergeCoalition
                split_ifs with hmpU
                · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨fun hEq => hmpN (hEq ▸ hTN hxT), hxU⟩))
                · exact hxU
            simp [hTne, hiff]
          rw [ψ.is_local, hresT, ← ψ.is_local, hp1_rep (mergeCarrier N S) (unanimity T) (mergedPlayer N) (Finset.mem_insert_self _ _)]
          refine Finset.sum_eq_zero fun A hA => ?_
          rw [Finset.mem_filter] at hA
          have hAne : A ≠ T := fun hEq => hmpN (hTN (hEq ▸ hA.2))
          rw [hdiv_unam T A hTne, if_neg hAne, mul_zero]
      have h2 : ∀ T ∈ N.powerset.filter Finset.Nonempty,
          ψ (mergeCarrier N S) (mergedGame N S (unanimity T)) (mergedPlayer N) * dividend v T =
          if (S ∩ T).Nonempty then p₁ (T.card - (S ∩ T).card + 1) * dividend v T else 0 := by
        intro T hT; rw [hunam T hT]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hTN, _⟩, hST⟩; exact ⟨hTN, hST⟩
      · rintro ⟨hTN, ⟨x, hx⟩⟩; exact ⟨⟨hTN, ⟨x, (Finset.mem_inter.mp hx).2⟩⟩, ⟨x, hx⟩⟩
    · intro φ ⟨hmg, _⟩ N v S hSN hSne
      rw [hmg N v S hSN hSne, hmerge_ext N v S hSN hSne]
  · -- Part 3: Sequential extension
    let φ_seq : GroupValue := GroupValue.ofFormula fun N v S =>
      ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), p₁ T.card * dividend v T
    have hseq_eval : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
        ∀ rank : ℕ → ℕ, IsOrderOn S rank →
          ∑ i ∈ S, ψ (N \ predecessors S rank i) (restrictGame (N \ predecessors S rank i) v) i =
          ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), p₁ T.card * dividend v T := by
      intro N v S hSN hSne rank hord
      have h1 : ∀ i ∈ S,
          ψ (N \ predecessors S rank i) (restrictGame (N \ predecessors S rank i) v) i =
          ∑ T ∈ N.powerset,
            if i ∈ T ∧ T ⊆ N \ predecessors S rank i then p₁ T.card * dividend v T else 0 := by
        intro i hiS
        have hiM : i ∈ N \ predecessors S rank i := by
          rw [Finset.mem_sdiff]; refine ⟨hSN hiS, ?_⟩
          simp [predecessors]
        rw [← ψ.is_local, hp1_rep (N \ predecessors S rank i) v i hiM, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hTsub, hiT⟩; exact ⟨hTsub.trans Finset.sdiff_subset, hiT, hTsub⟩
        · rintro ⟨_, hiT, hTsub⟩; exact ⟨hTsub, hiT⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ T ∈ N.powerset,
          (∑ i ∈ S, if i ∈ T ∧ T ⊆ N \ predecessors S rank i then p₁ T.card * dividend v T else 0) =
          if (S ∩ T).Nonempty then p₁ T.card * dividend v T else 0 := by
        intro T hT
        have hTN : T ⊆ N := Finset.mem_powerset.mp hT
        by_cases hST : (S ∩ T).Nonempty
        · rw [if_pos hST]
          obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (S ∩ T) rank hST
          have hi₀S : i₀ ∈ S := (Finset.mem_inter.mp hi₀_mem).1
          have hi₀T : i₀ ∈ T := (Finset.mem_inter.mp hi₀_mem).2
          have hi₀_sub : T ⊆ N \ predecessors S rank i₀ := by
            intro x hxT
            rw [Finset.mem_sdiff]
            refine ⟨hTN hxT, fun hxP => ?_⟩
            rw [predecessors, Finset.mem_filter] at hxP
            have hle := hi₀_min x (Finset.mem_inter.mpr ⟨hxP.1, hxT⟩)
            omega
          rw [Finset.sum_eq_single i₀]
          · rw [if_pos ⟨hi₀T, hi₀_sub⟩]
          · intro i hiS hine
            rw [if_neg]
            rintro ⟨hiT, hiSub⟩
            have hle := hi₀_min i (Finset.mem_inter.mpr ⟨hiS, hiT⟩)
            have hne_rk : rank i₀ ≠ rank i := fun hEq => hine (hord i₀ hi₀S i hiS hEq).symm
            have hlt : rank i₀ < rank i := by omega
            have hi₀P : i₀ ∈ predecessors S rank i := Finset.mem_filter.mpr ⟨hi₀S, hlt⟩
            exact (Finset.mem_sdiff.mp (hiSub hi₀T)).2 hi₀P
          · intro h; exact absurd hi₀S h
        · rw [if_neg hST]
          refine Finset.sum_eq_zero fun i hiS => ?_
          rw [if_neg]
          rintro ⟨hiT, _⟩
          exact hST ⟨i, Finset.mem_inter.mpr ⟨hiS, hiT⟩⟩
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    have hseq_eq : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ),
        φ_seq N v S = ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), p₁ T.card * dividend v T := by
      intro N v S
      unfold φ_seq GroupValue.ofFormula; dsimp only
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hdiv_res N T v (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
    refine ⟨φ_seq, ⟨?_, ?_⟩, ?_⟩
    · intro N v S hSN hSne rank hord
      rw [hseq_eq, hseq_eval N v S hSN hSne rank hord]
    · refine ⟨fun t _ => p₁ t, ⟨hp1_1, fun t q hq1 hqt => hp1_nn t (by omega)⟩, ?_⟩
      intro N v S _ _
      exact hseq_eq N v S
    · intro φ ⟨hseq, _⟩ N v S hSN hSne
      have hid : IsOrderOn S id := fun _ _ _ _ h => h
      rw [hseq N v S hSN hSne id hid, hseq_eq, hseq_eval N v S hSN hSne id hid]

end UnionShapley

