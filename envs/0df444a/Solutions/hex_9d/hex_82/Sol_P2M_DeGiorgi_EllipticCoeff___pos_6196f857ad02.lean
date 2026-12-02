-- Prove2me | solution 1 for P2M_DeGiorgi_EllipticCoeff___pos_6196f857ad02
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:36:49.048832+00:00
-- url     : https://prove2.me/submissions/4e270b0b-b5ea-45ac-864e-586801eb71a2

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution : 0 < A.Λ :=
  lt_of_lt_of_le A.hlam A.hΛ
end DeGiorgi.EllipticCoeff
