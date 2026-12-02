-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.map_AO_baseChange_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:53:47.703149+00:00
-- url     : https://prove2.me/submissions/7cfdb8c7-9b5f-41b9-8a28-41c8279e8c18

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_3e.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_map_smul_eq_scaleLat
import Theorems.hex_40.hex_e7.Thm_Formalism_MainNotions_IntegralHeckeForms_AO_baseChange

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
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host))
    (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (Sg : Set (Y.Dat i j b)) :
    (ThPsi Y i j b k Q ψ Sg).map ((AO Y i j b).baseChange (X.Ok i k)) =
      Formalism.IrreducibleCountingLemmas.TW.scaleLat ((D.what₂.restRowsFiniteGroupCard : ℕ) : X.Ok i k) (eThPsi Y i j b k Q ψ Sg) := by
  rw [AO_baseChange]
  exact map_smul_eq_scaleLat _ _ _
end Formalism.MainNotions.IntegralHeckeForms
