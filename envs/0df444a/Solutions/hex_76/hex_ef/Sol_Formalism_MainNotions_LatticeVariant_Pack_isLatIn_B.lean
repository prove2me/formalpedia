-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.isLatIn_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:29:53.557079+00:00
-- url     : https://prove2.me/submissions/0bc7dba2-0c88-4cf7-9aef-e422a4a44b03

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
import Theorems.hex_a6.hex_18.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_baseChange_eq_ext
import Theorems.hex_6e.hex_18.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_isLatIn_ext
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (psiAt nval SetHyp PsiOk partA partAT partC partD)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b) (k : ℕ) :
    IsLatIn (p.B.baseChange (X.Ok i k)) (p.VKk k) := by
  unfold Pack.VKk
  rw [Formalism.MainNotions.IntegralHeckeForms.Idx.baseChange_eq_ext, Formalism.MainNotions.IntegralHeckeForms.Idx.baseChange_eq_ext]
  exact Formalism.MainNotions.IntegralHeckeForms.Idx.isLatIn_ext (X.Ok_inj i k) _ (isLatIn_spanK p.fg)
end Pack
end Formalism.MainNotions.LatticeVariant
