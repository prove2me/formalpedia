-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.HTCoUniq.lamv_add_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:04:54.305607+00:00
-- url     : https://prove2.me/submissions/a3a0cd81-5fd7-48af-a5d6-e75c2d388b7f

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_b6.hex_de.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_mem_ball
import Theorems.hex_ca.hex_0a.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_mul_mem_ball
import Theorems.hex_a9.hex_03.Thm_Formalism_ELL_VeluIntegrality_mem_ball
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_8e.hex_9a.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_mem_ball
import Theorems.hex_3c.hex_9c.Thm_Formalism_L2_Th1_E_Shape_mem_ball
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_89.hex_4f.Thm_GlobalTheory_LambdaValuationPowers_lamv_mul
import Theorems.hex_fd.hex_38.Thm_GlobalTheory_LambdaValuationPowers_norm_lamv_le_one
import Theorems.hex_a0.hex_50.Thm_P2M_Formalism_BasicNotions_Examples__LB_mem_ball_a4fbc7617a44


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
open ReciprocityTheory.Neutral.Cmp
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
namespace GlobalTheory.LambdaValuationPowers.HTCoUniq
theorem _root_.solution {m : ℕ} {s t : G ℚ Ω} (hs : cycMod ℚ Ω l m s = 1) (ht : cycMod ℚ Ω l m t = 1) :
    lamv l m (s * t) - lamv l m s - lamv l m t ∈ ball ((l : Qbar l) ^ m) := by
  have e : lamv l m (s * t) - lamv l m s - lamv l m t = lamv l m s * (lamv l m t * (l : Qbar l) ^ m) := by
    rw [lamv_mul]; ring
  rw [e]
  exact mul_mem_ball (norm_lamv_le_one hs) (mul_mem_ball (norm_lamv_le_one ht) (mem_ball.2 le_rfl))
end GlobalTheory.LambdaValuationPowers.HTCoUniq
