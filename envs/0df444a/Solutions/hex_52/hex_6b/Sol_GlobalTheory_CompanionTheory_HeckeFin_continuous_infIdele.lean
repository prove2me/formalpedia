-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeFin.continuous_infIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:02:43.454066+00:00
-- url     : https://prove2.me/submissions/ae50f862-846d-4c33-8aea-7bba67c18803

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenEmbeddingVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeFin
variable (L : Type) [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.HeckeFin
theorem _root_.solution : Continuous (infIdele L) :=
  Continuous.units_map _ (continuous_id.prodMk continuous_const)
end GlobalTheory.CompanionTheory.HeckeFin
