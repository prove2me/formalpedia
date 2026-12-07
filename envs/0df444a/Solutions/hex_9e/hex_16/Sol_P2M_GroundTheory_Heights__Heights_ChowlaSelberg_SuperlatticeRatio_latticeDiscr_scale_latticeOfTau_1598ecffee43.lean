-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_SuperlatticeRatio_latticeDiscr_scale_latticeOfTau_1598ecffee43
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:07.348969+00:00
-- url     : https://prove2.me/submissions/01bc5655-05bb-4838-b4b0-d4c621b4c94d

import Mathlib
import Definitions.hex_4a.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_SuperlatticeRatio
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Definitions.hex_99.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhScale
import Definitions.hex_44.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PSuperlatticeRatio
import Theorems.hex_b8.hex_8f.Thm_GroundTheory_Global_Elliptic_discr_latticeOfTau
import Theorems.hex_ca.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhScale_latticeDiscr_scaleLattice_f37e8793911e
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio
theorem _root_.solution {c : ℂ} (hc : c ≠ 0) (σ : ℍ) :
    latticeDiscr (scaleLattice c (latticeOfTau σ).lattice) =
      (c ^ 12)⁻¹ * ((2 * Real.pi) ^ 12 * discriminant σ) := by
  rw [PhScale.latticeDiscr_scaleLattice _ hc, latticeDiscr_lattice, discr_latticeOfTau]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.SuperlatticeRatio
