-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldSymmMonochromaticPath_edges_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:21.044434+00:00
-- url     : https://prove2.me/submissions/26a904d7-d747-4086-ac06-715a641d96e7

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_ea.hex_50.Thm_MarshallHall_GeneralGrushko_unfoldPathEdges_comp
import Theorems.hex_91.hex_5d.Thm_MarshallHall_GeneralGrushko_unfoldPathEdges_reverse
import Theorems.hex_61.hex_f9.Thm_MarshallHall_GeneralGrushko_unfoldMonochromaticPath_edges_original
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
    ∀ z ∈ unfoldPathEdges L e₀
        (unfoldSymmMonochromaticPath L e₀ color p hp),
      ∃ f : AllArrow (V := V), z = Sum.inl f := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  induction p with
  | nil =>
      simp [unfoldSymmMonochromaticPath, unfoldPathEdges]
  | cons p e ih =>
      have htail : L.symmIsMonochromatic p color := by
        intro z hz
        exact hp z (by
          simp only [BinaryLabelling.symmPathLabels, List.mem_append]
          exact Or.inl hz)
      have ih' := ih htail
      cases e with
      | inl f =>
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
          rw [unfoldSymmMonochromaticPath, unfoldPathEdges_comp]
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact ih' z hz
          · exact unfoldMonochromaticPath_edges_original L e₀ color
              f.toPath hfmono z hz
      | inr f =>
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
          rw [unfoldSymmMonochromaticPath, unfoldPathEdges_comp]
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact ih' z hz
          · have hrev := unfoldPathEdges_reverse L e₀
                (unfoldMonochromaticPath L e₀ color f.toPath hfmono)
            rw [hrev] at hz
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
            have hw' : w ∈ unfoldPathEdges L e₀
                (unfoldMonochromaticPath L e₀ color f.toPath hfmono) :=
              List.mem_reverse.mp hw
            obtain ⟨g, hg⟩ := unfoldMonochromaticPath_edges_original
              L e₀ color f.toPath hfmono w hw'
            refine ⟨allArrowReverse g, ?_⟩
            rw [hg]
            rfl
end MarshallHall.GeneralGrushko
