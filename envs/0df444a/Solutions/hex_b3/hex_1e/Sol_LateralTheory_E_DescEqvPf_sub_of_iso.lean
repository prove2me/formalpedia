-- Prove2me | solution 1 for LateralTheory.E.DescEqvPf.sub_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:20.874618+00:00
-- url     : https://prove2.me/submissions/e3a6dd41-0386-418a-ae8a-a9fcf45aef33

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf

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
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.DescEqvPf
theorem _root_.solution {E E' : Spc} (i : E ≅ E') (F : Shv R) (n : ℤ) [Subsingleton (H R E' F n)] :
    Subsingleton (H R E F n) := by
  constructor; intro x y
  have hx : x = pull R i.hom F n (pull R i.inv F n x) := by rw [← pull_comp, i.hom_inv_id, pull_id]
  have hy : y = pull R i.hom F n (pull R i.inv F n y) := by rw [← pull_comp, i.hom_inv_id, pull_id]
  rw [hx, hy, Subsingleton.elim (pull R i.inv F n x) (pull R i.inv F n y)]
end LateralTheory.E.DescEqvPf
