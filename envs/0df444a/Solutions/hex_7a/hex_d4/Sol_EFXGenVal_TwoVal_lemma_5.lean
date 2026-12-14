-- Prove2me | solution 1 for EFXGenVal.TwoVal.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:16.908888+00:00
-- url     : https://prove2.me/submissions/95b3ac93-0ddf-4faf-bf53-3c5bb79d1011

import Mathlib
import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ec.hex_ec.Def_EFXGenVal_TwoVal_Setting

open LittleCharity.EFX EFXGenVal.TwoVal

private theorem kappa_upper {n m : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
    {X : Fin n → Finset (Fin m)} {a : Fin n} {S T : Finset (Fin m)}
    (hS : v a (X a) < v a S) (hT : T ⊆ S) (hp : v a (X a) < v a T) :
    kappa v X a S ≤ (T.card : ℕ∞) := by
  rw [kappa, if_pos hS]
  exact iInf₂_le T ⟨hT, hp⟩

private theorem kappa_lower {n m : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
    {X : Fin n → Finset (Fin m)} {a : Fin n} {S : Finset (Fin m)} {d : ℕ}
    (h : ∀ T ⊆ S, v a (X a) < v a T → d ≤ T.card) :
    (d : ℕ∞) ≤ kappa v X a S := by
  unfold kappa
  split
  · refine le_iInf₂ fun T hT => ?_
    exact_mod_cast h T hT.1 hT.2
  · exact le_top

theorem solution {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hnorm : IsNormalized v) (hmono : IsMonotoneVal v) (hnd : IsNonDegenerate v)
    (X : Fin n → Finset (Fin m)) (hX : IsPartialAllocation X)
    (g : Fin m) (hg : g ∈ pool X) (i j : Fin n)
    (hij : Champions v X g i j) (hne : ¬ Envies v X i j)
    (hi : ¬ Champions v X g i i) (hj : ¬ Champions v X g j j) :
    Decomposes v X g i j := by
  refine ⟨hij, ?_⟩
  rintro P ⟨hP, hpref, hmin⟩
  have hgp : g ∈ P := by
    by_contra h
    have hsub : P ⊆ X j := by
      intro x hx
      exact (Finset.mem_insert.mp (hP hx)).resolve_left (fun e => h (e ▸ hx))
    exact hne (hpref.trans_le (hmono i _ _ hsub))
  refine ⟨⟨Finset.singleton_subset_iff.mpr hgp, ?_⟩, ⟨hP, ?_⟩⟩
  · intro hsmall
    have hsub : P ⊆ insert g (X i) :=
      hsmall.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hself := hpref.trans_le (hmono i _ _ hsub)
    apply hi
    refine ⟨hself, fun a => (kappa_upper hself hsub hpref).trans (kappa_lower ?_)⟩
    intro T _ hT
    refine (Finset.card_le_card hsmall).trans ?_
    rw [Finset.card_singleton]
    apply Finset.card_pos.mpr
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hT
    exact (not_lt_of_ge (hmono a _ _ (Finset.empty_subset (X a)))) hT
  · intro hfull
    have hgj : g ∉ X j := by
      intro h
      exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
    have hself : v j (X j) < v j (insert g (X j)) := by
      refine lt_of_le_of_ne (hmono j _ _ (Finset.subset_insert _ _)) (hnd j _ _ ?_)
      intro e
      exact hgj (e.symm ▸ Finset.mem_insert_self g (X j))
    apply hj
    refine ⟨hself, fun a => le_trans ?_ (hij.2 a)⟩
    refine (kappa_upper hself (Finset.Subset.refl _) hself).trans (kappa_lower ?_)
    exact fun T hT hp => (Finset.card_le_card hfull).trans (hmin T hT hp)
