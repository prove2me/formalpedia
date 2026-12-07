-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_span_neg_pair_81c469f68ca5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:40.734598+00:00
-- url     : https://prove2.me/submissions/39c0749f-8ddc-4fe7-9bd3-ac2bcfc26826

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
theorem _root_.solution (a b : ℂ) :
    Submodule.span ℤ {-a, b} = Submodule.span ℤ ({a, b} : Set ℂ) := by
  rw [Submodule.span_insert, Submodule.span_insert, ← Set.neg_singleton, Submodule.span_neg]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
