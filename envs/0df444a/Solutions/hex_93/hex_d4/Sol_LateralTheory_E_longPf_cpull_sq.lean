-- Prove2me | solution 1 for LateralTheory.E.longPf.cpull_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:34:58.462347+00:00
-- url     : https://prove2.me/submissions/07780405-25c6-4033-80ee-994fdaccdc50

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Theorems.hex_7c.hex_5d.Thm_LateralTheory_E_longPf_cpull_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.longPf
open LateralTheory.E.CxDescPf
namespace LateralTheory.E.longPf
theorem _root_.solution {R : Type} [CommRing R] {A B C D : Cx R} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D)
    (w : f ≫ g = f' ≫ g') (I : Cx R) (n : ℤ) (x) :
    cpull f I n (cpull g I n x) = cpull f' I n (cpull g' I n x) := by
  rw [← cpull_comp, ← cpull_comp, w]
end LateralTheory.E.longPf
