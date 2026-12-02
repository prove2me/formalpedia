-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.safeSymmFoldData_of_nullPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:40.661105+00:00
-- url     : https://prove2.me/submissions/7983226c-5d90-4500-9e81-eea8c885f89b

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_7e.hex_c9.Thm_MarshallHall_GeneralGrushko_symmLabel_eq_allArrowLabel_oriented
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : L.symmPathRead p = 1)
    (hdecomp : ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
            foldSymmPathAvoid (symmOrientedArrow e) q) :
    ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
            foldSymmPathAvoid (symmOrientedArrow e) q ∧
            L.symmPathRead q =
              (separatedMap
                (allArrowLabel L (symmOrientedArrow e)))⁻¹ := by
  obtain ⟨c, e, q, hpq, hqavoid⟩ := hdecomp
  refine ⟨c, e, q, hpq, hqavoid, ?_⟩
  have hprod : L.symmPathRead e.toPath * L.symmPathRead q = 1 := by
    calc
      L.symmPathRead e.toPath * L.symmPathRead q =
          L.symmPathRead (e.toPath.comp q) :=
        (L.symmPathRead_comp e.toPath q).symm
      _ = L.symmPathRead p := by rw [hpq]
      _ = 1 := hp
  have hq' : L.symmPathRead q =
      (L.symmPathRead e.toPath)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  erw [L.symmPathRead_toPath] at hq'
  exact hq'.trans (congrArg (fun x => (separatedMap x)⁻¹)
    (symmLabel_eq_allArrowLabel_oriented (qV := qV) L e))
end MarshallHall.GeneralGrushko
