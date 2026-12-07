-- Prove2me | solution 2 for UpperTheory.V.Lit.Bor.shift_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:13.09051+00:00
-- url     : https://prove2.me/submissions/f0b4f3e2-2e80-4fec-8b57-acc6f2d7b426

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Bor
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution {A : Type} [Ring A] [Module ℝ A] (L : Lie E a →ₗ[ℝ] A) (r : ℝ) (X : Lie E a) :
    shift L r X = L X + (r * ell E a X) • (1 : A) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
