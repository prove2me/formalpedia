-- Prove2me | solution 1 for GlobalTheory.T.openKernel_ideleCharacter_trivial_finitePart_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:08:15.180013+00:00
-- url     : https://prove2.me/submissions/60cb4c3f-692c-4dd0-a64c-403401e08054

import Mathlib
import Definitions.hex_ee.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OpenKernelIdeleCharacterTrivialFinitePartOne
import Mathlib
import Definitions.hex_55.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatMMemOfLeHalf
import Definitions.hex_cc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OpenKernelIdeleCharacterTrivialFinitePartOneStatement
import Theorems.hex_72.hex_ac.Thm_GlobalTheory_UnivCover_OpenKerChar_map_eq_one_of_finPart_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CoverHalf Formalism.IndefR.FWT Formalism.L2.DIV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.UnivCover
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) {A : Type} [Group A] (χ : (AE D)ˣ →* A), IsOpen (χ.ker : Set (AE D)ˣ) → ∀ x : (AE D)ˣ, finPart D (x : AE D) = 1 → χ x = 1 := by
  first | exact @GlobalTheory.UnivCover.OpenKerChar.map_eq_one_of_finPart_eq_one | exact GlobalTheory.UnivCover.OpenKerChar.map_eq_one_of_finPart_eq_one | (intros; apply GlobalTheory.UnivCover.OpenKerChar.map_eq_one_of_finPart_eq_one <;> assumption)
