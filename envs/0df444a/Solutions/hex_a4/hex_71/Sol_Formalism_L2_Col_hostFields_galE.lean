-- Prove2me | solution 1 for Formalism.L2.Col.hostFields_galE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:38.764348+00:00
-- url     : https://prove2.me/submissions/081768f0-04bc-42be-9a50-eeb730c10857

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
namespace Formalism.L2.Col
theorem _root_.solution {φ₁ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ₁) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
    (hE : H.EQ ≤ LL) : IsGalois ℚ (hostFields H ι LL hE).E := by
  have h1 : Normal ℚ H.EQ := H.normal_EQ
  have h2 : IsGalois ℚ H.EQ := isGalois_iff.2 ⟨inferInstance, h1⟩
  exact h2
end Formalism.L2.Col
