-- Prove2me | solution 1 for GreedNorm.prune_configuration_set
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:05.64385+00:00
-- url     : https://prove2.me/submissions/5b2e243a-add0-4295-98ca-837901af7c72

import Mathlib
import Definitions.hex_c8.hex_1d.Def_SubsamplingSM_Offline_IsMonotoneSetFn
import Definitions.hex_0f.hex_08.Def_GreedNorm_cov
import Definitions.hex_a5.hex_c1.Def_GreedNorm_IsValidConf
import Definitions.hex_53.hex_fa.Def_GreedNorm_IsTBoundedConf

open GreedNorm

theorem solution {U : Type} [Fintype U] [DecidableEq U] {m : ℕ}
    (load : Fin m → Finset U → ℝ) (hmono : ∀ i, SubsamplingSM.Offline.IsMonotoneSetFn (load i))
    (A : Finset (Fin m × Finset U)) (hA : IsValidConf A) :
    ∃ π : Fin m × Finset U → Finset U,
      (∀ c ∈ A, π c ⊆ c.2) ∧
      (∀ c ∈ A, ∀ c' ∈ A, c ≠ c' → Disjoint (π c) (π c')) ∧
      cov (A.image (fun c => (c.1, π c))) = cov A ∧
      IsValidConf (A.image (fun c => (c.1, π c))) ∧
      (∀ c ∈ A, load c.1 (π c) ≤ load c.1 c.2) ∧
      ∀ (ε : ℝ) (t : ℕ → ℝ), IsTBoundedConf ε load t A →
        IsTBoundedConf ε load t (A.image (fun c => (c.1, π c))) := by
  classical
  let f : Fin m × Finset U → Finset U := fun c => if c ∈ A then c.2 else ∅
  obtain ⟨π,hπ,hsup,hdisj⟩ := Fintype.exists_disjointed_le f
  have hle : ∀ c ∈ A, π c ⊆ c.2 := by
    intro c hc
    simpa only [f,hc,↓reduceIte] using hπ c
  have hoff : ∀ c, c ∉ A → π c = ∅ := by
    intro c hc
    have h := hπ c
    simpa only [f,hc,↓reduceIte,Finset.le_eq_subset,Finset.subset_empty] using h
  have hload : ∀ c ∈ A, load c.1 (π c) ≤ load c.1 c.2 :=
    fun c hc => hmono c.1 _ _ (hle c hc)
  refine ⟨π,hle,fun c _ c' _ hne => hdisj hne,?_,?_,hload,?_⟩
  · have hc1 : cov (A.image (fun c => (c.1, π c))) = Finset.univ.sup π := by
      ext e
      simp only [cov,Finset.mem_biUnion,Finset.mem_image,Finset.mem_sup,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨d,⟨c,hc,rfl⟩,he⟩
        exact ⟨c,he⟩
      · rintro ⟨c,he⟩
        have hc : c ∈ A := by
          by_contra hn
          rw [hoff c hn] at he
          exact Finset.notMem_empty _ he
        exact ⟨(c.1,π c),⟨c,hc,rfl⟩,he⟩
    have hc2 : Finset.univ.sup f = cov A := by
      ext e
      simp only [Finset.mem_sup,Finset.mem_univ,true_and,cov,Finset.mem_biUnion]
      constructor
      · rintro ⟨c,he⟩
        have hc : c ∈ A := by
          by_contra hn
          simp [f,hn] at he
        exact ⟨c,hc,by simpa [f,hc] using he⟩
      · rintro ⟨c,hc,he⟩
        exact ⟨c,by simpa [f,hc] using he⟩
    exact hc1.trans (hsup.trans hc2)
  · intro i
    rw [Finset.filter_image]
    exact Finset.card_image_le.trans (hA i)
  · intro ε t ht ℓ hℓ
    rw [Finset.filter_image]
    apply Finset.card_image_le.trans
    apply le_trans (Finset.card_le_card ?_) (ht ℓ hℓ)
    intro c hc
    obtain ⟨hcA,hct⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hcA,lt_of_lt_of_le hct (hload c hcA)⟩
