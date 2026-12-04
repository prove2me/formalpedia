-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.eP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:05.177481+00:00
-- url     : https://prove2.me/submissions/7757bb07-4fb5-47fa-8ceb-6ca89550fa66

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (P : HeightOneSpectrum (𝓞 F) → Prop) : eP E P ∈ Formalism.L2.Herm.intAf F E :=
  (Formalism.L2.DIV.adS F E (Formalism.L2.DIV.idemAd P)).2
end Formalism.L2.GenusGluing.Gen
