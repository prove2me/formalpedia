-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_proof_18c755a3ee0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:21.960182+00:00
-- url     : https://prove2.me/submissions/1cdf1bd0-66cd-460f-b54f-88b5022ff5d6

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
import Theorems.hex_ca.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeDiscr_scaleLattice_f37e8793911e
import Theorems.hex_60.hex_21.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeArea_scaleLattice_9cd77d3d79ac
import Theorems.hex_50.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_lattice_cf9e27fa7b82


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
open GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.PhScale
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.PhScale
theorem _root_.solution : PhScale.Statement := by
  intro L c hc
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have hA : 0 < latticeArea L.lattice := ZLattice.covolume_pos _ _
  have hAπ : latticeArea L.lattice / Real.pi ≠ 0 := (div_pos hA Real.pi_pos).ne'
  have hD : ‖latticeDiscr L.lattice‖ ≠ 0 := by
    rw [latticeDiscr_lattice]
    exact norm_ne_zero_iff.2 (discr_ne_zero L)
  unfold logPeriod
  rw [latticeArea_scaleLattice L hc, latticeDiscr_scaleLattice _ hc, norm_mul, norm_inv, norm_pow,
    mul_div_assoc, Real.log_mul (pow_ne_zero _ hn) hAπ,
    Real.log_mul (inv_ne_zero (pow_ne_zero _ hn)) hD, Real.log_inv, Real.log_pow, Real.log_pow]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.ChowlaSelberg.PhScale
