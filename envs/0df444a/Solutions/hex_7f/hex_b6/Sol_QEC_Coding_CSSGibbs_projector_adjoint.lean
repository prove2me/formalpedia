-- Prove2me | solution 1 for QEC.Coding.CSSGibbs.projector_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T09:04:11.411263+00:00
-- url     : https://prove2.me/submissions/aa4b1ff7-4c9b-4a4e-92b8-3daaae167930

import Definitions.hex_ba.hex_0d.Def_QEC_Coding_CSS_Syndrome
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_ec.hex_8f.Def_QEC_Coding_Stabilizer_BasisAction
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_58.hex_82.Def_QEC_Coding_CSS_GibbsSyndrome_Projectors

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical PauliSymplectic StabilizerCode Semantics
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {κP κQ : Type} [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
namespace QEC.Coding.CSSGibbs
theorem _root_.solution (s : Word (ZMod 2) (Sum κP κQ)) :
    LinearMap.adjoint (projector P Q horth s) = projector P Q horth s :=
  jointStabilizerProjector_adjoint _ _ _
end QEC.Coding.CSSGibbs
