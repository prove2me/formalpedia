-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.scaleLat_map
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:47:22.831155+00:00
-- url     : https://prove2.me/submissions/8b931f9a-e735-48c6-a76e-6e6f40b481b3

import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open Formalism.IrreducibleCountingLemmas
theorem _root_.solution {R U₁ U₂ : Type} [CommRing R] [AddCommGroup U₁] [Module R U₁] [AddCommGroup U₂]
    [Module R U₂] (f : U₁ →ₗ[R] U₂) (c : R) (N' : Submodule R U₁) :
    TW.scaleLat c (N'.map f) = (TW.scaleLat c N').map f  := by
  unfold Formalism.IrreducibleCountingLemmas.TW.scaleLat
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext x
  simp

