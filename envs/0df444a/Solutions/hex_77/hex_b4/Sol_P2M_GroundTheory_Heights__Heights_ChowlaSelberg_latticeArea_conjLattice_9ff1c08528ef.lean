-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_conjLattice_9ff1c08528ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:36.597582+00:00
-- url     : https://prove2.me/submissions/46cc14ab-f14c-435c-bdef-0f8b040da3e0

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_e9.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhConj
import Theorems.hex_16.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_conjLattice_eq_comap_71f6f0982818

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
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (L : PeriodPair) :
    latticeArea (conjLattice L.lattice) = latticeArea L.lattice := by
  unfold latticeArea
  rw [conjLattice_eq_comap]
  exact ZLattice.covolume_comap L.lattice volume volume
    (e := Complex.conjLIE.toContinuousLinearEquiv) Complex.conjLIE.measurePreserving
end GroundTheory.Heights₂.Heights.ChowlaSelberg
