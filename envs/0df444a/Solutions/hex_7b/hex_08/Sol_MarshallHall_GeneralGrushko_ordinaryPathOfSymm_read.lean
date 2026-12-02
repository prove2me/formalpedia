-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.ordinaryPathOfSymm_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:51.565914+00:00
-- url     : https://prove2.me/submissions/35f443a8-ea1c-4824-abad-5ae0c298dbd9

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) a b) :
    L.pathRead (ordinaryPathOfSymm p) = L.symmPathRead p := by
  induction p with
  | nil => simp [ordinaryPathOfSymm, BinaryLabelling.pathRead, BinaryLabelling.pathLabels, factorWordProd]
  | @cons z y p e ih =>
      simp only [ordinaryPathOfSymm]
      change L.pathRead
          ((ordinaryPathOfSymm p).comp (symmArrowHom e).toPath) =
        L.symmPathRead (p.comp e.toPath)
      rw [L.pathRead_comp, ih]
      erw [L.pathRead_toPath, L.symmPathRead_comp, L.symmPathRead_toPath]
      cases e with
      | inl f => rfl
      | inr f =>
          dsimp [symmArrowHom, BinaryLabelling.symmLabel]
          erw [L.reverse_label]
end MarshallHall.GeneralGrushko
