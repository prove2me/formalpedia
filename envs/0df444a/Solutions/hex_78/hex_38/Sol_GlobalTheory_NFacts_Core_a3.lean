-- Prove2me | solution 1 for GlobalTheory.NFacts.Core.a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:19:53.819883+00:00
-- url     : https://prove2.me/submissions/50100f1f-29b7-4cd7-b034-bf473d66c709

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_e9.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_AutomorphicSideWildInertia
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NFacts
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.NFacts
namespace Core
theorem _root_.solution {D : D7} (h : Core D) (L : SizeData₂ D) : TwistedPlaces.adm3 L := h.what₂.rank L
end Core
end GlobalTheory.NFacts
