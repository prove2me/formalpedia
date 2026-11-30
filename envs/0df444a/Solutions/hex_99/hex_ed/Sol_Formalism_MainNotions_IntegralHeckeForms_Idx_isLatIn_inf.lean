-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.isLatIn_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:53:41.644372+00:00
-- url     : https://prove2.me/submissions/51200f83-efae-44a8-9628-fad38c38c8f5

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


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
theorem _root_.solution {M N V : Submodule R W} (hM : IsLatIn M V) (hN : IsLatIn N V) :
    IsLatIn (M ⊓ N) V := by
  refine ⟨?_, inf_le_left.trans hM.2.1, ?_⟩
  · have : IsNoetherian R M := isNoetherian_of_fg_of_noetherian M hM.1
    have h2 : ((M ⊓ N).comap M.subtype).FG := IsNoetherian.noetherian _
    have h3 := h2.map M.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 inf_le_left] at h3
  · intro x hx
    obtain ⟨c, hc, h⟩ := hM.2.2 x hx
    obtain ⟨c', hc', h'⟩ := hN.2.2 x hx
    refine ⟨c * c', mul_ne_zero hc hc', ?_, ?_⟩
    · rw [mul_comm, mul_smul]; exact M.smul_mem _ h
    · rw [mul_smul]; exact N.smul_mem _ h'
end Formalism.MainNotions.IntegralHeckeForms.Idx
