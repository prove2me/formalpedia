-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.integrality_of_commutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:01.89832+00:00
-- url     : https://prove2.me/submissions/0f18c6b7-aa1b-4a0f-ba8d-47189f658172

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_4d.hex_ff.Thm_Formalism_MainNotions_IntegralHeckeForms_sup_lattice_finitely_generated
import Theorems.hex_10.hex_03.Thm_Formalism_MainNotions_IntegralHeckeForms_hecke_preserves_sup_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (D : Formalism.BasicNotions.D7) (E : XD D) (h : IntegralityRemainder D E) (hB : Formalism.MainNotions.ExistsIdealDenominator.IntegralitySecondClauseSupLattice D) (hC : HeckeCommutation D) :
    adm3 D E := by
  intro i hi j hj b
  obtain ⟨h1, h3, h5, h6⟩ := h i hi j hj b
  exact ⟨h1, sup_lattice_finitely_generated D i j b, h3, fun k P hk => hecke_preserves_sup_lattice D hB hC i hi j hj b k P hk, h5, h6⟩
end Formalism.MainNotions.IntegralHeckeForms
