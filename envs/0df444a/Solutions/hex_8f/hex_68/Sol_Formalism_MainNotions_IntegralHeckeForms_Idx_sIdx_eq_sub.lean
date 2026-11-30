-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.sIdx_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:03:52.591611+00:00
-- url     : https://prove2.me/submissions/12d201fa-9b38-46f3-b2e0-218b23f56359

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_6f.hex_27.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_relLen_ne_top
import Theorems.hex_99.hex_ed.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_isLatIn_inf
import Theorems.hex_f5.hex_cb.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_relLen_inf
import Theorems.hex_09.hex_39.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_relLen_ne_top
import Theorems.hex_b3.hex_25.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_relLen_tower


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
open Formalism.MainNotions.IntegralHeckeForms.Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
namespace Formalism.MainNotions.IntegralHeckeForms.Idx
theorem _root_.solution {M N Q V : Submodule R W} (hM : IsLatIn M V) (hN : IsLatIn N V)
    (hQ : IsLatIn Q V) (hQM : Q ≤ M) (hQN : Q ≤ N) :
    Formalism.IrreducibleCountingLemmas.TW.sIdx M N = ((relLen M Q).toNat : ℤ) - ((relLen N Q).toNat : ℤ) := by
  have h1 := Formalism.IrreducibleCountingLemmas.TW.Idx.relLen_tower (le_inf hQM hQN) (inf_le_left : M ⊓ N ≤ M)
  have h2 := Formalism.IrreducibleCountingLemmas.TW.Idx.relLen_tower (le_inf hQM hQN) (inf_le_right : M ⊓ N ≤ N)
  rw [Formalism.IrreducibleCountingLemmas.TW.Idx.relLen_inf] at h1
  rw [inf_comm, Formalism.IrreducibleCountingLemmas.TW.Idx.relLen_inf] at h2
  have f0 := relLen_ne_top (isLatIn_inf hN hM) hQ
  have f1 := relLen_ne_top hM hN
  have f2 := relLen_ne_top hN hM
  rw [inf_comm] at h1
  unfold Formalism.IrreducibleCountingLemmas.TW.sIdx
  rw [h1, h2, ENat.toNat_add f0 f1, ENat.toNat_add f0 f2]
  push_cast
  ring
end Formalism.MainNotions.IntegralHeckeForms.Idx
