-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_safe_folded_marked_graph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:52.166173+00:00
-- url     : https://prove2.me/submissions/5e2410bf-3116-4d75-be78-bb876b289a3d

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_92.hex_f2.Thm_MarshallHall_GeneralGrushko_foldQuotient_card_lt
import Theorems.hex_65.hex_dc.Thm_MarshallHall_GeneralGrushko_foldSymmPathAvoid_cast
import Theorems.hex_4c.hex_84.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraphSymm_isGenerating
import Theorems.hex_e0.hex_80.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraphSymm_weaklyConnected
import Theorems.hex_45.hex_bd.Thm_MarshallHall_GeneralGrushko_safeSymmFoldData_of_nullPath
import Theorems.hex_a5.hex_35.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_cast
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
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (hab : a ≠ b)
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : M.labeling.symmPathRead p = 1)
    (hdecomp : ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
            foldSymmPathAvoid (symmOrientedArrow e) q)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected) :
    ∃ e₀ : AllArrow (V := V),
      ∃ ha : allArrowSource e₀ = a,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
          ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
          ((@Quiver.Symmetrify.of V qV).obj b),
          ∃ hq : foldSymmPathAvoid e₀ q,
            @MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
                (foldQuiver e₀) (foldHasReverse e₀)
                (foldedMarkedGraphSymm M e₀ ha q hq) ∧
            @MarkedBinaryGraph.WeaklyConnected n G H (foldVertex a b) _ _
                (foldQuiver e₀) (foldHasReverse e₀)
                (foldedMarkedGraphSymm M e₀ ha q hq) ∧
            Fintype.card (foldVertex a b) < Fintype.card V := by
  obtain ⟨c, e, q, hpq, hqavoid, hqread⟩ :=
    safeSymmFoldData_of_nullPath (qV := qV) M.labeling p hp hdecomp
  let e₀ := symmOrientedArrow e
  have ha : allArrowSource e₀ = a := by
    simpa [e₀] using symmOrientedArrow_source e
  have hct : c =
      (@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀) := by
    exact (symmOrientedArrow_target e).symm
  let q' := q.cast hct rfl
  have hqavoid' : foldSymmPathAvoid e₀ q' := by
    rw [show foldSymmPathAvoid e₀ q' ↔ foldSymmPathAvoid e₀ q by
      simpa [q'] using
        foldSymmPathAvoid_cast (e₀ := e₀) hct rfl q]
    exact hqavoid
  have hqread' : M.labeling.symmPathRead q' =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹ := by
    calc
      M.labeling.symmPathRead q' = M.labeling.symmPathRead q := by
        simpa [q'] using M.labeling.symmPathRead_cast hct rfl q
      _ = (separatedMap (allArrowLabel M.labeling e₀))⁻¹ := hqread
  refine ⟨e₀, ha, q', hqavoid', ?_, ?_, ?_⟩
  · exact foldedMarkedGraphSymm_isGenerating M e₀ ha q' hqavoid' hqread' hgen
  · exact foldedMarkedGraphSymm_weaklyConnected M e₀ ha q' hqavoid' hconn
  · exact foldQuotient_card_lt hab
end MarshallHall.GeneralGrushko
