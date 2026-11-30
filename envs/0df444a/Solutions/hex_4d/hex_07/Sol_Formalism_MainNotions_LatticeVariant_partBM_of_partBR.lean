-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.partBM_of_partBR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:40:52.603707+00:00
-- url     : https://prove2.me/submissions/758001bd-a741-430d-9181-63af78faabc4

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_93.hex_93.Thm_Formalism_MainNotions_LatticeVariant_IdxM_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : Formalism.BasicNotions.NData D.R D.host D.what₂}
  {X : Formalism.BasicNotions.NTw D.R D.host D.what₂ D.LL0 N} {Y : Formalism.BasicNotions.NExp D.R D.host D.what₂ D.LL0 N X}
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution {i : X.Tw} {F : RFam Y i}
    (hR : ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, RHyp Y i F j b) {Q : Finset (Formalism.BasicNotions.PlE D.host)} {k' : ℕ}
    {ψ' : X.RCG i Q →* (X.Ok i k')ˣ} {eps' : ℝ} (h : partBR Y i F Q k' ψ' eps') :
    partBM Y i F Q k' ψ' eps' := by
  obtain ⟨epsB, h0, hs, hb⟩ := h
  exact ⟨epsB, h0, hs, fun j hj b => ⟨(hb j hj b).1, IdxM_of (hR j hj b) (hb j hj b).1 (hb j hj b).2⟩⟩
end Formalism.MainNotions.LatticeVariant
