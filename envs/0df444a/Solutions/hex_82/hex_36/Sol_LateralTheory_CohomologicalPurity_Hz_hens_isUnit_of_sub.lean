-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.hens_isUnit_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:39.239468+00:00
-- url     : https://prove2.me/submissions/f707bd90-3999-400e-b2ed-6a1960cb7962

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Definitions.hex_9d.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootHensPf
import Theorems.hex_d8.hex_84.Thm_LateralTheory_CohomologicalPurity_Hz_hens_isUnit_of_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution {B : Type} [CommRing B] (J : Ideal B) (hJ : J ≤ Ideal.jacobson ⊥) (x y : B)
    (hxy : x - y ∈ J) (hy : IsUnit (Ideal.Quotient.mk J y)) : IsUnit x := by
  apply hens_isUnit_of_mk J hJ
  have : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := Ideal.Quotient.eq.mpr hxy
  rwa [this]
end LateralTheory.CohomologicalPurity.Hz
