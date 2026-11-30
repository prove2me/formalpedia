-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.NGAt_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:42:42.790007+00:00
-- url     : https://prove2.me/submissions/addb7bd5-ebd3-4ae3-88e7-2731af33c0ff

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_28.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_NGAt_of
import Theorems.hex_dc.hex_16.Thm_Formalism_MainNotions_BridgeLemma_NGEqStep_of
import Theorems.hex_d8.hex_7a.Thm_Formalism_MainNotions_BridgeLemma_NG_second_of_steps
import Theorems.hex_cb.hex_25.Thm_Formalism_MainNotions_BridgeLemma_NG_first_of_steps
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hOK : M.OK) (k c : ℕ) (C₀ C : ℝ) (hH : 1 ≤ P.Hp) (hC1 : (gainBoundConstant c C₀ : ℝ) ≤ C) (hC2 : (nongenericConstantNoGain c : ℝ) ≤ C)
    (X1 : ∀ (R : Reps P) (d0 : Datum P), NGSteps1 k R d0 c C₀)
    (X2 : ∀ (R : Reps P) (d0 : Datum P), NGSteps2 k R d0 c (fun t => ¬ BBne (H := H) t))
    (X3 : ∀ (R : Reps P) (d0 : Datum P), NGSteps2 k R d0 c (fun _ => True))
    (hE : P.PrimeTo → ∀ R : Reps P, NGEqStep' P R) : NGAt k P C := by
  have mono : ∀ C' : ℝ, C' ≤ C → P.Hp ^ (C' * ((r : ℝ) + 1) ^ 2) ≤ P.Hp ^ (C * ((r : ℝ) + 1) ^ 2) := fun C' h =>
    Real.rpow_le_rpow_of_exponent_le hH (mul_le_mul_of_nonneg_right h (by positivity))
  refine NGAt_of hOK k C (fun R d0 => ⟨?_, ?_, ?_⟩) (fun hP R => NGEqStep_of hP R (hE hP R))
  · refine le_trans (NG_first_of_steps (X1 R d0)) (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (mono _ hC1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact le_trans (NG_second_of_steps (X2 R d0)) (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mono _ hC2)) _)
  · exact le_trans (NG_second_of_steps (X3 R d0)) (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mono _ hC2)) _)
end Formalism.MainNotions.BridgeLemma
