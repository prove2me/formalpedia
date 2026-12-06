-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.exists_slice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:47.338397+00:00
-- url     : https://prove2.me/submissions/2c14e549-d29d-4e8a-8341-344dee848fef

import Theorems.hex_27.hex_23.Thm_PositivityTheory_Mix_Adapt_glue_inr
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_03.hex_d0.Thm_PositivityTheory_Mix_Adapt_continuous_glue
import Theorems.hex_49.hex_28.Thm_PositivityTheory_Mix_Adapt_glue_add
import Theorems.hex_c6.hex_11.Thm_PositivityTheory_Mix_Adapt_glue_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {κ κ₀ κ₁ : Type} (ε : κ ≃ κ₀ ⊕ κ₁)
variable [Fintype κ] [Fintype κ₁]
attribute [local simp] PositivityTheory.Mix.Adapt.glue_inr
theorem solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : κ₀ → V) :
    ∃ T : SchwartzMap (κ → V) ℂ →L[ℂ] SchwartzMap (κ₁ → V) ℂ, ∀ f b, T f b = f (glue ε a b) := by
  let L : (κ₁ → V) →L[ℝ] (κ → V) :=
    { toFun := fun b => glue ε 0 b
      map_add' := fun b b' => by rw [glue_add, add_zero]
      map_smul' := fun c b => by rw [glue_smul, smul_zero]; rfl
      cont := continuous_glue ε continuous_const continuous_id }
  have e : (fun b => glue ε a b) = fun b => glue ε a 0 + L b := funext fun b => by
    show _ = _ + glue ε 0 b
    rw [glue_add, add_zero, zero_add]
  have ht : Function.HasTemperateGrowth fun b => glue ε a b := by
    rw [e]; exact (Function.HasTemperateGrowth.const _).add L.hasTemperateGrowth
  have hl : AntilipschitzWith 1 fun b => glue ε a b := AntilipschitzWith.of_le_mul_dist fun b b' => by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro k
    simpa using dist_le_pi_dist (glue ε a b) (glue ε a b') (ε.symm (.inr k))
  exact ⟨SchwartzMap.compCLMOfAntilipschitz ℂ ht hl, fun f b => rfl⟩
