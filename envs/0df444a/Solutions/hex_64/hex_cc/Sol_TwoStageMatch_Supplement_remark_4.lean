-- Prove2me | solution 1 for TwoStageMatch.Supplement.remark_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:06:24.169702+00:00
-- url     : https://prove2.me/submissions/a5b820f5-c2e7-4fd0-b177-4a8f1b9df6b0

import Mathlib
import Definitions.hex_68.hex_8d.Def_TwoStageMatch_Supplement_Matroid

open TwoStageMatch
open TwoStageMatch.Supplement

/-- **Remark 4** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.16). There exists an optimum
online policy picking a matching `M₁*` in the first stage, where `M₁*` is a maximum unweighted
matching in the induced subgraph `G[D₁, S]`.

Stated on every instance (any bipartite graph, weights `w ≥ 0`, probabilities `π ∈ [0, 1]`): some
first-stage matching of maximum cardinality attains the maximum `OPT_online` of eq. (2).

**Formalization Note.** An online policy is determined by its first-stage matching `M₁`, the
second stage taking a maximum supply-weighted matching (p.10); its value is `onlineValue I M₁`,
the objective of (2), and `OPT_online` is the published `optOnline`. -/
theorem solution {D₁ D₂ S : Type*} [Fintype D₁] [Fintype D₂] [Fintype S] [DecidableEq D₁]
    [DecidableEq D₂] [DecidableEq S] (I : Instance D₁ D₂ S) :
    ∃ M, IsMaxCardMatching I.E firstStage Finset.univ M ∧ onlineValue I M = optOnline I := by
      classical
      have hmem : ∀ M, IsMatching I.E firstStage Finset.univ M →
          M ∈ matchings I.E firstStage Finset.univ := by
        intro M hM; simp [matchings, hM]
      have hmem' : ∀ M, M ∈ matchings I.E firstStage Finset.univ →
          IsMatching I.E firstStage Finset.univ M := by
        intro M hM; simpa [matchings] using hM
      have hle : ∀ M, IsMatching I.E firstStage Finset.univ M → onlineValue I M ≤ optOnline I := by
        intro M hM
        unfold optOnline
        exact Finset.le_sup' (fun M => weight I.w M + expect I fun A =>
          maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply M)) (hmem M hM)
      obtain ⟨M0, hM0, hM0eq⟩ := Finset.exists_mem_eq_sup'
        (matchings_nonempty I.E firstStage Finset.univ) (fun M => weight I.w M + expect I fun A =>
          maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply M))
      have hopt0 : onlineValue I M0 = optOnline I := hM0eq.symm
      have hP_nonneg : ∀ A, 0 ≤ arrivalProb I A := fun A =>
        mul_nonneg (Finset.prod_nonneg fun i _ => I.π_nonneg i)
          (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (I.π_le_one i))
      have hP_sum : ∑ A : Finset D₂, arrivalProb I A = 1 := by
        have := Fintype.prod_add (fun i => I.π i) (fun i => 1 - I.π i)
        simp only [add_sub_cancel, Finset.prod_const_one] at this
        unfold arrivalProb
        exact this.symm
      have hsec : ∀ (X : Finset (D₁ ⊕ D₂)) (Y : Finset S) (j : S),
          maxWeightMatch I.E I.w X Y ≤ I.w j + maxWeightMatch I.E I.w X (Y.erase j) := by
        intro X Y j
        obtain ⟨M2, hM2, hM2eq⟩ := Finset.exists_mem_eq_sup' (matchings_nonempty I.E X Y) (weight I.w)
        unfold maxWeightMatch
        rw [hM2eq]
        have hM2m : IsMatching I.E X Y M2 := by simpa [matchings] using hM2
        set M3 := M2.filter (fun e => e.2 ≠ j) with hM3def
        have hM3 : M3 ∈ matchings I.E X (Y.erase j) := by
          simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rw [hM3def, Finset.mem_filter] at he
            obtain ⟨h1, h2, h3⟩ := hM2m.1 e he.1
            exact ⟨h1, h2, Finset.mem_erase.mpr ⟨he.2, h3⟩⟩
          · intro e he e' he' h
            exact hM2m.2.1 e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 h
          · intro e he e' he' h
            exact hM2m.2.2 e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 h
        have h3 := Finset.le_sup' (weight I.w) hM3
        have hsub : matchedSupply M2 ⊆ insert j (matchedSupply M3) := by
          intro s hs
          simp only [matchedSupply, Finset.mem_image] at hs
          obtain ⟨e, he, rfl⟩ := hs
          by_cases hj : e.2 = j
          · exact Finset.mem_insert.mpr (Or.inl hj)
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hj⟩, rfl⟩)
        have hw : weight I.w M2 ≤ I.w j + weight I.w M3 := by
          unfold weight
          calc ∑ s ∈ matchedSupply M2, I.w s ≤ ∑ s ∈ insert j (matchedSupply M3), I.w s :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => I.w_nonneg s)
            _ ≤ I.w j + ∑ s ∈ matchedSupply M3, I.w s := by
                by_cases hj : j ∈ matchedSupply M3
                · rw [Finset.insert_eq_of_mem hj]; linarith [I.w_nonneg j]
                · rw [Finset.sum_insert hj]
        linarith
      have hmono : ∀ (M : Finset ((D₁ ⊕ D₂) × S)) (j : S), j ∉ matchedSupply M →
          ∀ M', matchedSupply M' = insert j (matchedSupply M) → onlineValue I M ≤ onlineValue I M' := by
        intro M j hj M' hM'
        unfold onlineValue weight expect
        rw [hM', Finset.sum_insert hj]
        have key : ∀ A, maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply M) ≤
            I.w j + maxWeightMatch I.E I.w (secondStage A)
              (Finset.univ \ insert j (matchedSupply M)) := by
          intro A
          have h := hsec (secondStage A) (Finset.univ \ matchedSupply M) j
          have heq : (Finset.univ \ matchedSupply M).erase j =
              Finset.univ \ insert j (matchedSupply M) := by
            ext s; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, not_or]
          rw [heq] at h; exact h
        have hsum : ∑ A : Finset D₂, arrivalProb I A *
              maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply M) ≤
            I.w j + ∑ A : Finset D₂, arrivalProb I A *
              maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ insert j (matchedSupply M)) := by
          calc _ ≤ ∑ A : Finset D₂, arrivalProb I A * (I.w j + maxWeightMatch I.E I.w (secondStage A)
                  (Finset.univ \ insert j (matchedSupply M))) :=
                Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (key A) (hP_nonneg A)
            _ = _ := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum, one_mul]
        linarith
      have hsame : ∀ M M' : Finset ((D₁ ⊕ D₂) × S), matchedSupply M' = matchedSupply M →
          onlineValue I M ≤ onlineValue I M' := by
        intro M M' h
        unfold onlineValue weight; rw [h]
      have hins : ∀ (M : Finset ((D₁ ⊕ D₂) × S)) (e : (D₁ ⊕ D₂) × S),
          IsMatching I.E firstStage Finset.univ M →
          (I.E e.1 e.2 ∧ e.1 ∈ firstStage ∧ e.2 ∈ Finset.univ) → (∀ x ∈ M, x.1 ≠ e.1) →
          (∀ x ∈ M, x.2 ≠ e.2) → IsMatching I.E firstStage Finset.univ (insert e M) := by
        intro M e hM he h1 h2
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with hy | hy
          · rw [hy]; exact he
          · exact hM.1 y hy
        · intro y hy z hz h
          rcases Finset.mem_insert.mp hy with hy | hy <;>
            rcases Finset.mem_insert.mp hz with hz | hz
          · rw [hy, hz]
          · rw [hy] at h; exact absurd h.symm (h1 z hz)
          · rw [hz] at h; exact absurd h (h1 y hy)
          · exact hM.2.1 y hy z hz h
        · intro y hy z hz h
          rcases Finset.mem_insert.mp hy with hy | hy <;>
            rcases Finset.mem_insert.mp hz with hz | hz
          · rw [hy, hz]
          · rw [hy] at h; exact absurd h.symm (h2 z hz)
          · rw [hz] at h; exact absurd h (h2 y hy)
          · exact hM.2.2 y hy z hz h
      have hsubm : ∀ M M' : Finset ((D₁ ⊕ D₂) × S), IsMatching I.E firstStage Finset.univ M →
          M' ⊆ M → IsMatching I.E firstStage Finset.univ M' := by
        intro M M' hM h
        exact ⟨fun e he => hM.1 e (h he), fun e he e' he' => hM.2.1 e (h he) e' (h he'),
          fun e he e' he' => hM.2.2 e (h he) e' (h he')⟩
      obtain ⟨N, hN, hNmax⟩ := Finset.exists_max_image (matchings I.E firstStage Finset.univ)
        Finset.card (matchings_nonempty _ _ _)
      have hOptne : ((matchings I.E firstStage Finset.univ).filter
          (fun M => onlineValue I M = optOnline I)).Nonempty :=
        ⟨M0, Finset.mem_filter.mpr ⟨hM0, hopt0⟩⟩
      obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image _ (fun M => (M ∩ N).card) hOptne
      rw [Finset.mem_filter] at hM
      obtain ⟨hMm, hMopt⟩ := hM
      have hMm' := hmem' M hMm
      have hNm := hmem' N hN
      refine ⟨M, ⟨hMm', ?_⟩, hMopt⟩
      intro M' hM'
      refine le_trans (hNmax M' (hmem M' hM')) ?_
      by_contra hlt
      push Not at hlt
      have hinjN : Set.InjOn Prod.fst (N : Set ((D₁ ⊕ D₂) × S)) :=
        fun a ha b hb h => hNm.2.1 a ha b hb h
      have hinjM : Set.InjOn Prod.fst (M : Set ((D₁ ⊕ D₂) × S)) :=
        fun a ha b hb h => hMm'.2.1 a ha b hb h
      have hc : (M.image Prod.fst).card < (N.image Prod.fst).card := by
        rw [Finset.card_image_of_injOn hinjN, Finset.card_image_of_injOn hinjM]; exact hlt
      obtain ⟨i, hiN, hiM⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      obtain ⟨e, heN, rfl⟩ := Finset.mem_image.mp hiN
      have heM : e ∉ M := fun h => hiM (Finset.mem_image_of_mem _ h)
      have hne1 : ∀ x ∈ M, x.1 ≠ e.1 := fun x hx h => hiM (Finset.mem_image.mpr ⟨x, hx, h⟩)
      have key : ∃ M', IsMatching I.E firstStage Finset.univ M' ∧
          onlineValue I M ≤ onlineValue I M' ∧ M ∩ N ⊂ M' ∩ N := by
        by_cases hj : ∃ x ∈ M, x.2 = e.2
        · obtain ⟨x, hxM, hxe⟩ := hj
          have hxN : x ∉ N := fun h => hne1 x hxM (congrArg Prod.fst (hNm.2.2 x h e heN hxe))
          refine ⟨insert e (M.erase x), ?_, ?_, ?_⟩
          · refine hins _ e (hsubm M _ hMm' (Finset.erase_subset _ _)) (hNm.1 e heN)
              (fun y hy => hne1 y (Finset.mem_of_mem_erase hy)) ?_
            intro y hy h
            exact Finset.ne_of_mem_erase hy
              (hMm'.2.2 y (Finset.mem_of_mem_erase hy) x hxM (h.trans hxe.symm))
          · apply hsame
            ext s
            simp only [matchedSupply, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨y, hy | ⟨_, hy⟩, rfl⟩
              · exact ⟨x, hxM, by rw [hy, hxe]⟩
              · exact ⟨y, hy, rfl⟩
            · rintro ⟨y, hy, rfl⟩
              by_cases hyx : y = x
              · exact ⟨e, Or.inl rfl, by rw [hyx, hxe]⟩
              · exact ⟨y, Or.inr ⟨hyx, hy⟩, rfl⟩
          · have hsub : M ∩ N ⊆ insert e (M.erase x) ∩ N := by
              intro y hy
              rw [Finset.mem_inter] at hy ⊢
              refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hy.1⟩), hy.2⟩
              rintro rfl; exact hxN hy.2
            exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨e,
              Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, heN⟩,
              fun h => heM (Finset.mem_inter.mp h).1⟩
        · push Not at hj
          refine ⟨insert e M, hins M e hMm' (hNm.1 e heN) hne1 hj, ?_, ?_⟩
          · apply hmono M e.2
            · intro h
              obtain ⟨y, hy, hy2⟩ := Finset.mem_image.mp h
              exact hj y hy hy2
            · simp [matchedSupply, Finset.image_insert]
          · have hsub : M ∩ N ⊆ insert e M ∩ N :=
              Finset.inter_subset_inter_right (Finset.subset_insert _ _)
            exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨e,
              Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, heN⟩,
              fun h => heM (Finset.mem_inter.mp h).1⟩
      obtain ⟨M'', hM''m, hM''v, hM''s⟩ := key
      have hM''opt : onlineValue I M'' = optOnline I :=
        le_antisymm (hle M'' hM''m) (hMopt ▸ hM''v)
      have := hMmax M'' (Finset.mem_filter.mpr ⟨hmem M'' hM''m, hM''opt⟩)
      exact absurd this (not_le.mpr (Finset.card_lt_card hM''s))
