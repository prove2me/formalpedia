-- Prove2me | solution 1 for SoberonConvexBody.BallLocalization.momentMinimum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:25.628037+00:00
-- url     : https://prove2.me/submissions/2b89a629-821f-43b7-ba47-d7d52330abfc

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness
namespace SoberonConvexBody.BallLocalization
theorem _root_.solution (I : Walsh4.Index) : momentMinimum ≤ coordinateMoment I := by
  exact Finset.inf'_le coordinateMoment (Finset.mem_univ I)
end SoberonConvexBody.BallLocalization
