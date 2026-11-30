-- Prove2me | solution 1 for EdenVerified.p07_attractor_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:12:17.018415+00:00
-- url     : https://prove2.me/submissions/4076b86d-10a9-483a-8a4d-30d98d0a5b68

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
import Theorems.hex_87.hex_80.Thm_Eden_attractor_minimal


set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
namespace EdenVerified
theorem _root_.solution :
    ∀ {c : ℝ} {C : Set PhaseSpace} (hcompact : IsCompact C)
    (hC : UniformlyAttractsBounded c C),
    attractor ⊆ C :=
  @Eden.attractor_minimal
end EdenVerified
