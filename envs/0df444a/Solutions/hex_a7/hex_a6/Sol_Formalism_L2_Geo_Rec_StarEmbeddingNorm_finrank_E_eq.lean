-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.finrank_E_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:42:27.293931+00:00
-- url     : https://prove2.me/submissions/8dab687b-4a03-44bd-b1c0-51db3a0efbc3

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
variable (D : D7)
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution : finrank ℚ D.host.E = 2 * D.R.f := by
  have h2 : D.R.f = 2 * D.R.ord := rfl
  rw [D.host.finrank_cmField, h2]
  ring
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
