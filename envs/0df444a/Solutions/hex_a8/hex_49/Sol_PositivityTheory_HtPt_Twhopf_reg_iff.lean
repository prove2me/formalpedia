-- Prove2me | solution 1 for PositivityTheory.HtPt.Twhopf.reg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:26.856812+00:00
-- url     : https://prove2.me/submissions/a6fb1cfe-3ba2-4ad1-88e8-d80e70caacc9

import Mathlib
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Theorems.hex_ec.hex_0e.Thm_PositivityTheory_HtPt_Twhopf_top_le_of_mem
import Theorems.hex_4e.hex_5a.Thm_PositivityTheory_HtPt_Twhopf_sec_inj
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_BT_RegDenom_valHom_apply
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_apply
import Theorems.hex_f9.hex_86.Thm_PositivityTheory_HtPt_Unc_sec_inj
import Theorems.hex_ed.hex_91.Thm_PositivityTheory_HtPt_Unc_top_le_of_le
import Theorems.hex_e1.hex_a3.Thm_PositivityTheory_HtPt_Unc_top_le_of_mem
import Theorems.hex_e4.hex_c5.Thm_PositivityTheory_HtPt_Unc_valAt_restrict
import Theorems.hex_27.hex_fa.Thm_PositivityTheory_HtPt_Unc_valHom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Twhopf
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens) (f : T → FractionRing R), (∀ g ∈ U, Γ.RegularAt f g) ↔ ∃ s : Γ(Γ.G.left, U), ∀ (t : T) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U), valAt (Γ.pt t).left U h s = f t := by
  intro R _ _ T _ _ Γ U f
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ g hg => ⟨U, hg, s, hs⟩⟩
  choose W hW s hs using fun g : U => h g.1 g.2
  let V : U → Γ.G.left.Opens := fun g => W g ⊓ U
  let sf : ∀ g : U, Γ(Γ.G.left, V g) := fun g =>
    (Γ.G.left.presheaf.map (homOfLE (inf_le_left : V g ≤ W g)).op).hom (s g)
  have hsf : ∀ (g : U) (t : T) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ V g), valAt (Γ.pt t).left (V g) h (sf g) = f t :=
    fun g t h => (valAt_restrict _ _ h (top_le_of_le _ inf_le_left h) _).trans (hs g t _)
  have hcomp : TopCat.Presheaf.IsCompatible Γ.G.left.sheaf.1 V sf := by
    intro a b
    have := sec_inj R T Γ (V a ⊓ V b)
      ((Γ.G.left.presheaf.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op).hom (sf a) -
        (Γ.G.left.presheaf.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op).hom (sf b)) (fun t h => by
          rw [← SubOrder.valHom_apply, map_sub, SubOrder.valHom_apply, SubOrder.valHom_apply,
            valAt_restrict _ _ h (top_le_of_le _ inf_le_left h),
            valAt_restrict _ _ h (top_le_of_le _ inf_le_right h), hsf, hsf, sub_self])
    exact sub_eq_zero.1 this
  obtain ⟨σ, hσ, -⟩ := Γ.G.left.sheaf.existsUnique_gluing' V U (fun g => homOfLE inf_le_right)
    (fun g hg => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g, hg⟩, hW ⟨g, hg⟩, hg⟩) sf hcomp
  refine ⟨σ, fun t ht => ?_⟩
  let x : Spec (CommRingCat.of (FractionRing R)) := default
  let g : U := ⟨(Γ.pt t).left x, ht (Set.mem_univ x)⟩
  have hg : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ V g := top_le_of_mem (Γ.pt t).left x ⟨hW g, g.2⟩
  exact (valAt_restrict _ (homOfLE (inf_le_right : V g ≤ U)) hg ht σ).symm.trans
    ((congrArg (valAt (Γ.pt t).left (V g) hg) (hσ g)).trans (hsf g t hg))
end PositivityTheory.HtPt.Twhopf
