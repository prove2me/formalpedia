-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.contragredientIrreducible_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:09:59.401472+00:00
-- url     : https://prove2.me/submissions/64dc692c-7a0e-49b8-af66-c852b83c6595

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
import Theorems.hex_5c.hex_d0.Thm_Formalism_MainNotions_G_ColumnFamilies_dualOperators_isGLRep
import Theorems.hex_8e.hex_bf.Thm_Formalism_MainNotions_G_ColumnFamilies_dominant_dualWeight
import Theorems.hex_3f.hex_c9.Thm_Formalism_MainNotions_G_ColumnFamilies_contragredient_span_highestWeight_eq_top
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ContragredientIrreducibleGeneratedByHighestWeight := by
  unfold Formalism.MainNotions.G.ColumnFamilies.ContragredientIrreducibleGeneratedByHighestWeight
  intro p _ O _ _ _ _ S n V _ _ _ _ E mu v v' hI hH
  haveI : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨W, hWf, hvW, hWs⟩ := hI.1.2.1 v
  haveI : FiniteDimensional (KK O) V := by
    have hle : (⊤ : Submodule (KK O) V) ≤ W := by
      rw [← hI.2.2.2, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      induction hu using Submonoid.closure_induction_left with
      | one => exact hvW
      | mul_left x hx y _ ih =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hx
        exact hWs a b _ ih
    have hWt : W = ⊤ := top_le_iff.1 hle
    subst hWt
    exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule (KK O) V) rfl)
  exact ⟨dualOperators_isGLRep E hI.1, dominant_dualWeight hI.2.1, hH, contragredient_span_highestWeight_eq_top D hI hH.1⟩
end Formalism.MainNotions.G.ColumnFamilies
