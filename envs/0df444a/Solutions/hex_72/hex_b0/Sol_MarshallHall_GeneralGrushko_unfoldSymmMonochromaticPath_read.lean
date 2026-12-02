-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldSymmMonochromaticPath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:41.311703+00:00
-- url     : https://prove2.me/submissions/5e04df8e-9627-4423-ab9b-3056472e2917

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_6b.hex_e3.Thm_MarshallHall_GeneralGrushko_unfoldMonochromaticPath_read
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) x y)
    (hp : L.symmIsMonochromatic p color) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _
      (unfoldSymmMonochromaticPath L e₀ color p hp)) =
      L.symmPathRead p := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  induction p with
  | nil =>
      simp [unfoldSymmMonochromaticPath, BinaryLabelling.pathRead,
        BinaryLabelling.symmPathRead, BinaryLabelling.pathLabels,
        BinaryLabelling.symmPathLabels, factorWordProd]
  | cons p e ih =>
      have htail : L.symmIsMonochromatic p color := by
        intro z hz
        exact hp z (by
          simp only [BinaryLabelling.symmPathLabels, List.mem_append]
          exact Or.inl hz)
      cases e with
      | inl f =>
          rw [unfoldSymmMonochromaticPath, BinaryLabelling.pathRead_comp,
            ih htail]
          have hecolor :
              binarySumIndex (G := G) (H := H) (L.label f) = color := by
            exact hp (L.label f) (by
              simp only [BinaryLabelling.symmPathLabels, List.mem_append,
                List.mem_singleton, BinaryLabelling.symmLabel]
              exact Or.inr trivial)
          have hfmono : L.IsMonochromatic f.toPath color := by
            intro z hz
            have hz' : z = L.label f := by
              erw [L.pathLabels_toPath] at hz
              exact List.mem_singleton.mp hz
            rw [hz']
            exact hecolor
          rw [unfoldMonochromaticPath_read L e₀ color f.toPath hfmono,
            ← Path.comp_toPath_eq_cons, L.symmPathRead_comp,
            L.symmPathRead_toPath]
          erw [L.pathRead_toPath]
          simp [BinaryLabelling.symmLabel]
      | inr f =>
          rw [unfoldSymmMonochromaticPath, BinaryLabelling.pathRead_comp,
            ih htail]
          have hecolor :
              binarySumIndex (G := G) (H := H) (L.label f) = color := by
            have h := hp (L.symmLabel (Sum.inr f)) (by
              simp only [BinaryLabelling.symmPathLabels, List.mem_append,
                List.mem_singleton]
              exact Or.inr trivial)
            change binarySumIndex (G := G) (H := H)
              (factorWordInv (L.label f)) = color at h
            simpa only [binarySumIndex_factorWordInv] using h
          have hfmono : L.IsMonochromatic f.toPath color := by
            intro z hz
            have hz' : z = L.label f := by
              erw [L.pathLabels_toPath] at hz
              exact List.mem_singleton.mp hz
            rw [hz']
            exact hecolor
          rw [BinaryLabelling.pathRead_reverse,
            unfoldMonochromaticPath_read L e₀ color f.toPath hfmono,
            ← Path.comp_toPath_eq_cons, L.symmPathRead_comp,
            L.symmPathRead_toPath]
          erw [L.pathRead_toPath]
          simp [BinaryLabelling.symmLabel, separatedMap_factorWordInv]
end MarshallHall.GeneralGrushko
