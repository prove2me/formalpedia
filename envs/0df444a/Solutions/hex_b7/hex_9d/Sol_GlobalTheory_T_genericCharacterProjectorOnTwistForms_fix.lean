-- Prove2me | solution 1 for GlobalTheory.T.genericCharacterProjectorOnTwistForms_fix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:27:21.378247+00:00
-- url     : https://prove2.me/submissions/4b4db259-bf30-4b7d-a192-f4b3cf9b4fe2

import Mathlib
import Definitions.hex_07.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericCharacterProjectorOnTwistFormsFix
import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericCharacterProjectorOnTwistFormsFixStatement
import Theorems.hex_4c.hex_40.Thm_GlobalTheory_HeightCounting_FormsStep_piKop_fix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S) (i : T.Tw) (j : ℕ) (b : Bool),
    ∀ y ∈ Fm0T D T S In.rho In.chi In.θ i j b, piKop D T S In i j b y = y := by
  first | exact @GlobalTheory.HeightCounting.FormsStep.piKop_fix | (intros; apply GlobalTheory.HeightCounting.FormsStep.piKop_fix <;> all_goals assumption)
