-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.dedekindZeta_residue_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:21:56.574572+00:00
-- url     : https://prove2.me/submissions/326c5d1f-8f54-4525-bd46-139eb3e300c4

import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_f1.hex_79.Def_Formalism_FlagUnipotentLattices_SubmoduleGeneratorsBound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_13.hex_d8.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SumComplexEmbeddingsEqSumInfinitePlace
import Definitions.hex_ac.hex_c1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumTupleOfLatticeSumTuple
import Definitions.hex_6d.hex_9c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCover
import Definitions.hex_5b.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCoveringDivisor
import Definitions.hex_4a.hex_50.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Residue
import Definitions.hex_4c.hex_e0.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoveringOfTransferenceVariant
import Theorems.hex_e7.hex_c9.Thm_dedekind_residue_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
namespace Formalism.HermitianLatticeCounting.P
theorem _root_.solution : Formalism.HermitianLatticeCounting.S7.DedekindZetaResidueBound := dedekind_residue_bound
end Formalism.HermitianLatticeCounting.P
