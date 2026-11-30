-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.ExpDat.all_data_isotypicPartsInternalDirectSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:10.918134+00:00
-- url     : https://prove2.me/submissions/647e5c39-b8c0-4a55-9abf-22d82f6e0ba1

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
variable (Y)
variable {Y}
namespace Formalism.MainNotions.IntegralHeckeForms
namespace ExpDat
theorem _root_.solution {E : ExpDat Y} (h : IsotypicPartsInternalDirectSum Y E) : IsotypicPartsInternalDirectSum Y (ExpDat.all Y) := by
  intro i hi j hj b
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h i hi j hj b
  exact ⟨h1, h2, h3, h4, fun a ha => ha.2.1, fun k Q ψ hψ hu a ha => ha.2.2.1 k Q ψ hψ hu⟩
end ExpDat
end Formalism.MainNotions.IntegralHeckeForms
