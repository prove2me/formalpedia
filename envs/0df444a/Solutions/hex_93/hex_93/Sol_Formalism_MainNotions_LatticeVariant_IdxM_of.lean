-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.IdxM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:55.755588+00:00
-- url     : https://prove2.me/submissions/8b476ec5-7b78-44be-8325-98f5cb3d0fdb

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
import Theorems.hex_7c.hex_29.Thm_Formalism_MainNotions_LatticeVariant_isLatIn_spanK
import Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
import Theorems.hex_7b.hex_1c.Thm_UpperTheory_Reformulated_B_CayleySignature_isLatIn_spanK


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
theorem _root_.solution {i : X.Tw} {F : RFam Y i} {j : ℕ} {b : Bool} (hR : RHyp Y i F j b) {k : ℕ}
    {Q : Finset (Formalism.BasicNotions.PlE D.host)} {ψ : Formalism.ConjugateSelfDual.G D.host.E N.Om →* (X.Ok i k)ˣ} {e : ℝ}
    (hlat : IsLatIn (F.ThPsi j b k Q ψ) (F.VKk j b k))
    (h : Formalism.MainNotions.IntegralHeckeForms.sIdx (X.l i) ((F.B j b).baseChange (X.Ok i k)) (F.ThPsi j b k Q ψ) ≤
      Formalism.MainNotions.IntegralHeckeForms.sIdx (X.l i) (F.B j b) (F.Th j b) + e) :
    IdxM Y i F j b k Q ψ e := by
  intro O' _ _ _ _ _ _ hinj hfin M hM
  have hB : IsLatIn (F.B j b) ((F.VK j b).restrictScalars (X.O i)) := isLatIn_spanK hR.1
  have hTfg : (F.Th j b).FG := by
    rw [← hR.2.2.2.2.2.2.1]
    exact Submodule.fg_span ((F.S j b).finite_toSet.image _)
  have hT : IsLatIn (F.Th j b) ((F.VK j b).restrictScalars (X.O i)) := by
    rw [← hR.2.2.2.2.2.2.2.1]
    exact isLatIn_spanK hTfg
  have := X.Ok_fin i k
  exact Formalism.MainNotions.IntegralHeckeForms.Idx.transfer (X.Ok_inj i k) hinj (X.l i) hB hT hlat e h hM
end Formalism.MainNotions.LatticeVariant
