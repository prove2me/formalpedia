-- Prove2me | solution 1 for Formalism.L2.Col.atW_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T09:54:15.458265+00:00
-- url     : https://prove2.me/submissions/647efa00-98e0-439a-9a57-38c3f68b56fa

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.Col
theorem _root_.solution {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
    [IsScalarTower (𝓞 K) K V'] (w : HeightOneSpectrum (𝓞 K)) (f : V →ₗ[K] V')
    (L : Submodule (𝓞 K) V) :
    atW w (L.map (f.restrictScalars (𝓞 K))) = (atW w L).map (f.restrictScalars (Ow w)) := by
  unfold atW
  rw [Submodule.map_span]
  rfl
end Formalism.L2.Col
