-- Prove2me | solution 1 for LateralTheory.E.LeafCochainVanishPf.free_ext_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:27.403983+00:00
-- url     : https://prove2.me/submissions/cc643522-ce6b-45c2-a6fd-b645584084ed

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
import Definitions.hex_9f.hex_b9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCochainVanishPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafCochainVanishPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafCochainVanishPf
theorem _root_.solution (P : PSh) (G : Shv R) (φ : (free R).obj P ⟶ G)
    (h : ∀ (U : Scheme.{0}) (x : P.obj (op U)), (φ.hom.app (op U)).hom (freeGen R P U x) = 0) : φ = 0 := by
  have h0 : (0 : (free R).obj P ⟶ G).hom = 0 := rfl
  refine Sheaf.hom_ext ?_
  rw [h0]
  refine sheafify_hom_ext _ _ _ G.property ?_
  ext U : 2
  refine ModuleCat.free_hom_ext (fun x => ?_)
  exact (h U.unop x.down).trans (by erw [Limits.comp_zero]; rfl)
end LateralTheory.E.LeafCochainVanishPf
