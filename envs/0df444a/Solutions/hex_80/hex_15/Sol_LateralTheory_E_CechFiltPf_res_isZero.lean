-- Prove2me | solution 1 for LateralTheory.E.CechFiltPf.res_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:56:03.449927+00:00
-- url     : https://prove2.me/submissions/9631ad66-d093-46ed-8adb-1a4ab590cade

import Definitions.hex_c1.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_CechLevel
import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf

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
open LateralTheory LateralTheory.E LateralTheory.E.CechFiltPf
universe u v
namespace LateralTheory.E.CechFiltPf
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (j : ℤ) (hj : j < 0) : IsZero ((res R F).X j) := by
  unfold res InjectiveResolution.cochainComplex
  exact HomologicalComplex.isZero_extend_X _ _ _ (fun i => by
    show (i : ℤ) ≠ j
    omega)
end LateralTheory.E.CechFiltPf
