-- Prove2me | solution 2 for GlobalTheory.InertTwUnit.cast_finsum_rat
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:22:29.859964+00:00
-- url     : https://prove2.me/submissions/bac251e7-7355-4f15-b898-5628bf9ea706

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_0b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedQuadraticDatumAtInertPlaceStatement
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnramifiedProductUnitaryGroupsStatement
import Definitions.hex_cb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfReciprocalInvAlgWithPolyStatement
import Definitions.hex_30.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasePointTwistedHermUnimodularEqSelfDualStatement
import Definitions.hex_4f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralUnitGLEqHermitianLatticeCoStatement
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugacyClassesEquivUnitsModNormsNonspliStatement
import Definitions.hex_31.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStableTwistedOrbitalUnitEqLatticeSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertTwUnit
theorem _root_.solution {ι : Type} (f : ι → ℚ) : ((∑ᶠ i, f i : ℚ) : ℂ) = ∑ᶠ i, (f i : ℂ) := by
  by_cases hf : (Function.support f).Finite
  · exact map_finsum (Rat.castHom ℂ) hf
  · rw [finsum_of_infinite_support hf, finsum_of_infinite_support]
    · simp
    · simpa [Function.support] using hf
