-- Prove2me | solution 1 for MetricCodes.Spherical.packing_witness_feasible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:32.365393+00:00
-- url     : https://prove2.me/submissions/e92e7f23-45ce-4ac8-a56f-45c5413ee3b7

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_61.hex_71.Thm_MetricCodes_Numerics_packing_witness_domain
import Theorems.hex_17.hex_68.Thm_MetricCodes_Numerics_packing_spectral_certificate

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
namespace MetricCodes.Spherical
theorem _root_.solution :
    Feasible MetricCodes.Numerics.packingS
      MetricCodes.Numerics.packingA MetricCodes.Numerics.packingB := by
  exact ⟨MetricCodes.Numerics.packing_witness_domain.2.2.1,
    MetricCodes.Numerics.packing_witness_domain.2.2.2,
    MetricCodes.Numerics.packing_spectral_certificate⟩
end MetricCodes.Spherical
