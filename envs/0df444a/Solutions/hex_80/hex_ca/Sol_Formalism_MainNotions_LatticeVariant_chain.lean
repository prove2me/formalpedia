-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:12.704127+00:00
-- url     : https://prove2.me/submissions/59d3c493-8f72-40cd-b83a-41b62f1e3201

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
import Theorems.hex_9d.hex_a1.Thm_Formalism_MainNotions_LatticeVariant_AdmQ_sub
import Theorems.hex_08.hex_d4.Thm_Formalism_MainNotions_LatticeVariant_quantumMinor_row_removal_chain
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod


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
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
open Classical
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution (hF : FrobEx N) (h12 : AugmentationCompatibility Y) (i : X.Tw) (hi : X.NonzeroIndexPlace i) (M : ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool)
    (Q'' Q : Finset (PlE D.host)) (hs : Q'' ⊆ Q) (hQ : AdmQ Y i Q M) (hQ'' : ConjCl Q'') :
    AdmQ Y i Q'' M ∧
    ∃ ops : List (PlE D.host × ℤ × G D.host.E N.Om), 2 * ops.length = (Q \ Q'').card ∧
      (∀ o ∈ ops, o.1 ∈ Q \ Q'' ∧ (o.2.1 = 1 ∨ o.2.1 = -1) ∧ IsFrob (N.plOm.1 o.1) (normV o.1) o.2.2) ∧
      ∀ a : Y.Dat i j b, Disjoint Q (Y.lev i j b a) →
        (projA i hs M).toLinearMap.lTensor (Y.Fm i j b) (Y.thU i j b Q M a) =
          (ops.map fun o => PqTw Y i j b Q'' M o.1
            (o.2.1 • Multiplicative.toAdd (Y.delU i Q'' M o.2.2))).prod (Y.thU i j b Q'' M a) :=
  ⟨AdmQ.sub h12 hi hs hQ hQ'', quantumMinor_row_removal_chain hF h12 i hi M j hj b Q'' hQ'' _ Q hs hQ rfl⟩
end Formalism.MainNotions.LatticeVariant
