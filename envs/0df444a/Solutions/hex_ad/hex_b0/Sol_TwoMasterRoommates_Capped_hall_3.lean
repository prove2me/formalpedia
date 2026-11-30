-- Prove2me | solution 1 for TwoMasterRoommates.Capped.hall_3
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:00:40.969707+00:00
-- url     : https://prove2.me/submissions/3a4bebda-5983-4901-a7f6-28f4b8c255ab

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin


set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace TwoMasterRoommates.Capped

/-- Equation (3), on arbitrary finite equal-sized populations, without distinctness of ranks. -/
theorem _root_.solution {S W R : Type} [Fintype S] [Fintype W] [LinearOrder R]
    (r : S → R) (d : W → R) (hcard : Fintype.card S = Fintype.card W) :
    (∃ σ : S ≃ W, ∀ s, r s ≤ d (σ s)) ↔
      ∀ t : R, Fintype.card {w // d w ≤ t} ≤ Fintype.card {s // r s ≤ t} := by
  classical
  constructor
  · rintro ⟨σ,hσ⟩ t
    let f : {w // d w ≤ t} → {s // r s ≤ t} :=
      fun w => ⟨σ.symm w.1, (hσ (σ.symm w.1)).trans (by simpa using w.2)⟩
    apply Fintype.card_le_of_injective f
    intro x y h
    exact Subtype.ext (σ.symm.injective (congrArg Subtype.val h))
  · intro h
    let R' : W → S → Prop := fun w s => r s ≤ d w
    obtain ⟨f,hf,hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R').1 (by
      intro A
      by_cases hA : A.Nonempty
      · obtain ⟨w,hw,hmax⟩ := A.exists_max_image d hA
        calc
          A.card ≤ (Finset.univ.filter fun w' => d w' ≤ d w).card :=
            Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax x hx⟩)
          _ ≤ (Finset.univ.filter fun s => r s ≤ d w).card := by
            simpa only [Fintype.card_subtype] using h (d w)
          _ ≤ (Finset.univ.filter fun s => ∃ v ∈ A, R' v s).card :=
            Finset.card_le_card (fun s hs =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,(Finset.mem_filter.mp hs).2⟩)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hA])
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hcard.symm⟩)
    refine ⟨e.symm,fun s => ?_⟩
    have hh := hR (e.symm s)
    change r (e (e.symm s)) ≤ d (e.symm s) at hh
    simpa only [Equiv.apply_symm_apply] using hh


end TwoMasterRoommates.Capped
