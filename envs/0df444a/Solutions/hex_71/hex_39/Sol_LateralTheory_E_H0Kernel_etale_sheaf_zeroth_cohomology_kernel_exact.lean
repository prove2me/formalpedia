-- Prove2me | solution 1 for LateralTheory.E.H0Kernel.etale_sheaf_zeroth_cohomology_kernel_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:09:51.115448+00:00
-- url     : https://prove2.me/submissions/40401ada-59bb-4bd6-b723-8572839bf61a

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
import Definitions.hex_f3.hex_4b.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel
import Theorems.hex_e9.hex_be.Thm_LateralTheory_E_H0Kernel_locSurj
import Theorems.hex_55.hex_8c.Thm_LateralTheory_E_H0Kernel_exists_epi
import Theorems.hex_0c.hex_e2.Thm_LateralTheory_E_H0Kernel_locally_factors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf
namespace LateralTheory.E.H0Kernel
theorem _root_.solution : EtaleDerivedDegreeZeroHomologyKernelLocallyVanishes := by
  intro B q M U x hx
  obtain ⟨T, e, he, H⟩ := exists_epi (C := SShv B q)
    (P := (presheafToSheaf (EtTop B) _).obj ((FP (ULift.{1} (ZMod q))).obj U)) x hx
  have := locSurj B q e
  obtain ⟨Z, hZ, hc⟩ := locally_factors (EtTop B) (ULift.{1} (ZMod q)) e
  refine ⟨Z, hZ, fun U' a ha => ?_⟩
  obtain ⟨c, hc⟩ := hc U' a ha
  have h := H _ c
  rw [← hc] at h
  exact h
end LateralTheory.E.H0Kernel
