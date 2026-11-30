-- Prove2me | solution 1 for LateralTheory.E.LeafGlueDimPf.dim_Sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:46.085174+00:00
-- url     : https://prove2.me/submissions/a2073049-1e1f-4703-9d73-f1fd09ce42c8

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_0d.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueDimPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueDimPf
namespace LateralTheory.E.LeafGlueDimPf
theorem _root_.solution {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (A : Subalgebra Ω L) :
    topologicalKrullDim (Sp A) = ringKrullDim A :=
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A
end LateralTheory.E.LeafGlueDimPf
