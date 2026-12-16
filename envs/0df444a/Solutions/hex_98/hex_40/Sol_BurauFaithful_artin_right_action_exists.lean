-- Prove2me | solution 1 for BurauFaithful.artin_right_action_exists
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:07:25.126614+00:00
-- url     : https://prove2.me/submissions/4583452d-ef71-46ed-b432-be37f7d35803

import Definitions.hex_e7.hex_67.Def_BraidsLinksMCG_ArtinBraidGroup
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo
import Theorems.hex_47.hex_9d.Thm_BraidsLinksMCG_cor_1_8_3_artin_representation_faithful

open BraidsLinksMCG

theorem solution (n : ℕ) :
    ∃ R : ArtinBraidGroup n →* (Monoid.End (FreeGroup (Fin n)))ᵐᵒᵖ,
      ∀ i : Fin (n - 1), (R (sigma i)).unop = artinEndo n i := by
  obtain ⟨xi, hxi, -⟩ := cor_1_8_3_artin_representation_faithful n
  -- the generator relations, read in `B_n`
  have rel : ∀ r ∈ braidRels n,
      FreeGroup.lift (fun i : Fin (n - 1) => (sigma i : ArtinBraidGroup n)) r = 1 := by
    intro r hr
    have hmk : FreeGroup.lift (fun i : Fin (n - 1) => (sigma i : ArtinBraidGroup n)) =
        PresentedGroup.mk (braidRels n) := FreeGroup.ext_hom _ _ (fun i => by
      rw [FreeGroup.lift_apply_of]; rfl)
    rw [hmk]
    exact PresentedGroup.one_of_mem hr
  have hrev : ∀ r ∈ braidRels n,
      FreeGroup.lift (fun i : Fin (n - 1) => MulOpposite.op (sigma i : ArtinBraidGroup n)) r = 1 := by
    intro r hr
    have h1 := rel r hr
    rcases hr with ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩
    · apply MulOpposite.unop_injective
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, MulOpposite.unop_mul,
        MulOpposite.unop_inv, MulOpposite.unop_op, MulOpposite.unop_one] at h1 ⊢
      have hc : sigma i * sigma j = (sigma j * sigma i : ArtinBraidGroup n) := by
        have := mul_inv_eq_one.mp h1
        exact mul_inv_eq_iff_eq_mul.mp this
      calc (sigma j)⁻¹ * ((sigma i)⁻¹ * (sigma j * sigma i) : ArtinBraidGroup n)
          = (sigma i * sigma j)⁻¹ * (sigma j * sigma i) := by group
        _ = 1 := by rw [hc, inv_mul_cancel]
    · apply MulOpposite.unop_injective
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, MulOpposite.unop_mul,
        MulOpposite.unop_inv, MulOpposite.unop_op, MulOpposite.unop_one] at h1 ⊢
      have hc := mul_inv_eq_one.mp h1
      calc ((sigma j * (sigma i * sigma j))⁻¹ * (sigma i * (sigma j * sigma i)) : ArtinBraidGroup n)
          = (sigma j * sigma i * sigma j)⁻¹ * (sigma i * sigma j * sigma i) := by group
        _ = 1 := by rw [← hc, inv_mul_cancel]
  let rev : ArtinBraidGroup n →* (ArtinBraidGroup n)ᵐᵒᵖ := PresentedGroup.toGroup hrev
  let toEnd : MulAut (FreeGroup (Fin n)) →* Monoid.End (FreeGroup (Fin n)) :=
    { toFun := fun e => (e.toMonoidHom : FreeGroup (Fin n) →* FreeGroup (Fin n))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(MonoidHom.op (toEnd.comp xi)).comp rev, fun i => ?_⟩
  have hr : rev (sigma i) = MulOpposite.op (sigma i) := PresentedGroup.toGroup.of _
  rw [MonoidHom.comp_apply, hr]
  apply MonoidHom.ext
  intro w
  exact hxi i w
