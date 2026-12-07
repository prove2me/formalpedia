-- Prove2me | solution 2 for LateralTheory.E.LeafTensFactorPf.sheafHom_ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:50:25.807629+00:00
-- url     : https://prove2.me/submissions/da0a9d88-24e9-4ae9-af43-e31f16f927c0

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Definitions.hex_1e.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensFactorPf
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
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensFactorPf
theorem solution {R : Type} [CommRing R] {F G : Shv R} (f g : F ⟶ G)
    (h : ∀ (U : Scheme.{0}) (y : Sec F U), Sec.map f y = Sec.map g y) : f = g := by 
  first | (apply Subtype.ext; assumption) | (ext; simp_all) | (ext _; simp_all) | (ext _ _; simp_all) | (apply Subtype.ext; ext; simp_all)
