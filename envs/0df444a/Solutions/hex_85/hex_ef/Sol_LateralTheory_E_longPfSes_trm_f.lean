-- Prove2me | solution 1 for LateralTheory.E.longPfSes.trm_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:09:58.218485+00:00
-- url     : https://prove2.me/submissions/06abee06-3734-4d8b-8fe3-ce42a1c752f3

import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Definitions.hex_3b.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_longPfSes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.longPfSes
open LateralTheory.E.CxDescPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.longPfSes
theorem _root_.solution {K L : Cx R} (g : K ⟶ L) (N : ℕ) (i : ℤ) (h : -(N : ℤ) ≤ i) :
    (trm g N).f i = (trX K N i h).hom ≫ g.f i ≫ (trX L N i h).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom g _ (eF N i h)
end LateralTheory.E.longPfSes
