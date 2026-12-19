-- Prove2me | solution 1 for InverseGalois.fundamentalGroup_punctured_plane_free
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:29:27.789632+00:00
-- url     : https://prove2.me/submissions/1b051a67-a714-45f6-82b3-c304562ebc3d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_52.hex_01.Thm_InverseGalois_fundamentalGroup_punctured_plane_succ
set_option autoImplicit false

theorem solution
    (S : Finset ℂ) (x : ℂ) (hx : x ∉ (S : Set ℂ)) :
    Nonempty (FundamentalGroup {z : ℂ // z ∉ (S : Set ℂ)} ⟨x, hx⟩
      ≃* FreeGroup (Fin S.card)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have e : {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)} ≃ₜ ℂ :=
      { toFun := fun z => z.1
        invFun := fun z => ⟨z, by simp⟩
        left_inv := fun z => rfl
        right_inv := fun z => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id (fun z => by simp) }
    haveI : ContractibleSpace {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)} :=
      e.contractibleSpace_iff.mpr inferInstance
    haveI : SimplyConnectedSpace {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)} := inferInstance
    have hsub : Subsingleton (FundamentalGroup {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)} ⟨x, hx⟩) :=
      ⟨fun p q => by
        have h := SimplyConnectedSpace.paths_homotopic (X := {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)}) (x := ⟨x, hx⟩) (y := ⟨x, hx⟩)
        have hh : ∀ (p q : FundamentalGroup {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)} ⟨x, hx⟩), p = q := by
          intro p q
          obtain ⟨p', rfl⟩ := Quot.exists_rep p
          obtain ⟨q', rfl⟩ := Quot.exists_rep q
          exact Quot.sound (h p' q')
        exact hh p q⟩
    have hE : IsEmpty (Fin (∅ : Finset ℂ).card) := by rw [Finset.card_empty]; infer_instance
    have hU1 : Unique (FundamentalGroup {z : ℂ // z ∉ (((∅ : Finset ℂ)) : Set ℂ)} ⟨x, hx⟩) :=
      ⟨⟨1⟩, fun a => hsub.elim _ _⟩
    have hU2 : Unique (FreeGroup (Fin (∅ : Finset ℂ).card)) := inferInstance
    exact ⟨MulEquiv.ofUnique⟩
  · obtain ⟨S', ha', rfl⟩ : ∃ S' : Finset ℂ, a ∉ S' ∧ S = insert a S' :=
      ⟨S.erase a, by simp, (Finset.insert_erase ha).symm⟩
    obtain ⟨e⟩ := InverseGalois.fundamentalGroup_punctured_plane_succ S' a x ha' hx
    have hc : (insert a S').card = S'.card + 1 := Finset.card_insert_of_notMem ha'
    exact ⟨e.trans (FreeGroup.freeGroupCongr (finCongr hc.symm))⟩
