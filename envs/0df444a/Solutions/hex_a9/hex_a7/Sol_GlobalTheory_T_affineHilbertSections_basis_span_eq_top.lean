-- Prove2me | solution 1 for GlobalTheory.T.affineHilbertSections_basis_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:14:29.275244+00:00
-- url     : https://prove2.me/submissions/54849db3-0a3d-4438-b257-fd7d492ea991

import Mathlib
import Definitions.hex_d9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTop
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTopStatement
import Theorems.hex_4a.hex_e0.Thm_GlobalTheory_HilbAff_span_gen_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W : Z.affineOpens), Submodule.span Γ(Z, W) (Set.range fun j => GlobalTheory.HilbAff.gen A B y W (e j)) = ⊤ := by
  first | (exact @GlobalTheory.HilbAff.span_gen_eq_top) | (exact GlobalTheory.HilbAff.span_gen_eq_top) | (intros; apply GlobalTheory.HilbAff.span_gen_eq_top  <;> assumption)
end _root_.GlobalTheory.T
