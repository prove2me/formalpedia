-- Prove2me | solution 1 for LateralTheory.E.LeafTensFactorPf.addHom_usmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:17.013135+00:00
-- url     : https://prove2.me/submissions/e7c2faa5-03e4-45c3-b235-1cbd4a5ca090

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
namespace LateralTheory.E.LeafTensFactorPf
theorem _root_.solution {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (n : ℤˣ) (x : A) :
    φ (n • x) = n • φ x := by
  rw [Units.smul_def, Units.smul_def]; exact map_zsmul _ _ _
end LateralTheory.E.LeafTensFactorPf
