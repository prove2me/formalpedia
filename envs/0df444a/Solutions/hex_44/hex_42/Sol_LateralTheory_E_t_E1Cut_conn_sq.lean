-- Prove2me | solution 1 for LateralTheory.E.t_E1Cut.conn_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:27.407162+00:00
-- url     : https://prove2.me/submissions/2f69c458-0154-4a8d-995e-6c50f95c0da1

import Definitions.hex_c4.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEOne
import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Theorems.hex_2d.hex_e0.Thm_LateralTheory_E_t_E1Cut_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E1Cut
namespace LateralTheory.E.t_E1Cut
theorem _root_.solution (R : Type) [CommRing R] {E E' G G' : Spc} {f : E ⟶ E'} {g : G ⟶ G'} {a : E ⟶ G} {b : E' ⟶ G'} (w : f ≫ b = a ≫ g)
    {F : Shv R} (ha : Eqv R a F) (hb : Eqv R b F) (n : ℤ) : Conn R f F n ↔ Conn R g F n :=
  and_congr (forall_congr' fun j => imp_congr_right fun _ => (sq R w ha hb j).1) (sq R w ha hb n).2
end LateralTheory.E.t_E1Cut
