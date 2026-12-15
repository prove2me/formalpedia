-- Prove2me | solution 1 for Noncomputability.Advances.Strong.exponent_from_constructions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:19:55.428332+00:00
-- url     : https://prove2.me/submissions/e1f9d87f-729e-4120-b2c6-61d0fd618884

import Definitions.hex_3f.hex_ca.Def_NCCode06
import Definitions.hex_45.hex_d6.Def_NCCode07
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Strong.Reduction -/
section
/-! # The promised strong converse exponent problem -/
namespace Noncomputability.Advances.Strong

theorem exponent_from_constructions (tests : HardTests) (entropy : EntropyConstruction)
    (ε : ℝ) (_he : 0 < ε) : ¬ EstimatesExponent ε :=
  operational_reduction tests entropy pauli_transfer ε

end Noncomputability.Advances.Strong
end

open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem solution : ∀ (tests : HardTests) (entropy : EntropyConstruction)
    (ε : ℝ) (he : 0 < ε), ¬ EstimatesExponent ε :=
  @Noncomputability.Advances.Strong.exponent_from_constructions
