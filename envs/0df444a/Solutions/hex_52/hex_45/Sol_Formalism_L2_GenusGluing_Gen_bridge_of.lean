-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.bridge_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:36:24.254402+00:00
-- url     : https://prove2.me/submissions/aeff170f-8253-4d1c-92cd-7da7d0b41aeb

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF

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
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (h1 : LocToAd) (h2 : AdToLoc) : Bridge := by
  intro F E _ _ _ _ _ _ hc n hW
  exact ⟨h1 F E hc n, h2 F E hc n hW⟩
end Formalism.L2.GenusGluing.Gen
