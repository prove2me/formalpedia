-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S3x2.coe_red
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:21.99763+00:00
-- url     : https://prove2.me/submissions/3d4f2fb2-25d7-42d6-8ee7-82ced449d685

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_40.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReductionSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x2
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.S3
variable (o : Type) [CommRing o] [IsLocalRing o]
local notation "𝔽" => IsLocalRing.ResidueField o
theorem solution (ι : Type) [Fintype ι] [DecidableEq ι] (g : GL ι o) :
    (red o ι g : Matrix ι ι 𝔽) = (g : Matrix ι ι o).map (IsLocalRing.residue o) := by 
  rfl
