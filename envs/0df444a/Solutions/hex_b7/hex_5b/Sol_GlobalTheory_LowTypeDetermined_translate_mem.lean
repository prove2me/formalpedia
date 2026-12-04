-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:36:14.580489+00:00
-- url     : https://prove2.me/submissions/255fe613-22d7-4e56-98c3-2778133b7cb2

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Theorems.hex_d2.hex_9b.Thm_GlobalTheory_LowTypeDetermined_isUnit_of_mem
import Theorems.hex_f4.hex_bc.Thm_GlobalTheory_LowTypeDetermined_conj_mem_lie
import Theorems.hex_fe.hex_93.Thm_GlobalTheory_LowTypeDetermined_exp_mul_eq
import Theorems.hex_0c.hex_6e.Thm_GlobalTheory_LowTypeDetermined_prod_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) {h : Matrix (Fin n) (Fin n) ℂ}
    (hh : h ∈ Formalism.QuantumDeterminants.UH G) {w : H} (hw : w ∈ smooth G ρ) : ρ h w ∈ smooth G ρ := by
  intro k Xs hX
  have hX' := fun i => conj_mem_lie hG hh (hX i)
  have h1 := ((ρ h).restrictScalars ℝ).contDiff.comp (hw k _ hX')
  convert h1 using 2 with t
  have e1 := hρ.1.2 _ (expProd_mem hG hX t) _ hh
  have e2 := hρ.1.2 _ hh _ (expProd_mem hG hX' t)
  rw [prod_mul_eq h _ _ fun i => exp_mul_eq (isUnit_of_mem hG hh) (Xs i) (t i), e2] at e1
  exact (congrArg (fun A : H →L[ℂ] H => A w) e1).symm
end GlobalTheory.LowTypeDetermined
