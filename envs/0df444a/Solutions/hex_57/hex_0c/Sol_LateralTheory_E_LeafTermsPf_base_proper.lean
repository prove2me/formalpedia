-- Prove2me | solution 1 for LateralTheory.E.LeafTermsPf.base_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:00.648876+00:00
-- url     : https://prove2.me/submissions/9046824d-3bd2-42c0-9f0c-90a9cb84ee8c

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
import Theorems.hex_a0.hex_11.Thm_LateralTheory_E_LeafTermsPf_toPb_ofPb
import Theorems.hex_c8.hex_94.Thm_LateralTheory_E_LeafTermsPf_ofPb_toPb
import Theorems.hex_15.hex_e4.Thm_LateralTheory_E_LeafTermsPf_base_zero_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
namespace LateralTheory.E.LeafTermsPf
theorem _root_.solution [IsProper f] : ∀ n : ℕ, IsProper (WidePullback.base (fun _ : Fin n => f))
  | 0 => by
    have := base_zero_iso f
    first | infer_instance | exact MorphismProperty.of_isIso (P := @IsProper) _
  | n + 1 => by
    have := solution n
    have hi : IsIso (toPb f n) := ⟨⟨ofPb f n, toPb_ofPb f n, ofPb_toPb f n⟩⟩
    have : WidePullback.base (fun _ : Fin (n + 1) => f) = toPb f n ≫ pullback.fst _ _ ≫ WidePullback.base _ := by
      rw [toPb, pullback.lift_fst_assoc, WidePullback.lift_base]
    rw [this]
    infer_instance
end LateralTheory.E.LeafTermsPf
