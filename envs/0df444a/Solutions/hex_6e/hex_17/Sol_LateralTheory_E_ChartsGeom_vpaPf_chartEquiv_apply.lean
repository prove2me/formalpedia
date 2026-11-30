-- Prove2me | solution 1 for LateralTheory.E.ChartsGeom_vpaPf.chartEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:49.996708+00:00
-- url     : https://prove2.me/submissions/24edb3e2-c42c-451f-a5a1-3c598a6c22f8

import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
import Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
open LateralTheory LateralTheory.E LateralTheory.E.ChartsGeom_vpaPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
namespace LateralTheory.E.ChartsGeom_vpaPf
theorem _root_.solution {Z : Scheme.{0}} {U : Z.Opens} (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ)
    (B : Subalgebra A K) (hr : φ.range = B.toSubring) (s : Γ(Z, U)) : ((chartEquiv φ hi B hr s : B) : K) = φ s := rfl
end LateralTheory.E.ChartsGeom_vpaPf
