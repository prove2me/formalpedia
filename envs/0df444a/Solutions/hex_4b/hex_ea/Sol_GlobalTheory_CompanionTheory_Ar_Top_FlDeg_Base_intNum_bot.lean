-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base.intNum_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:27.873121+00:00
-- url     : https://prove2.me/submissions/7c8d04de-f9da-434c-960b-7563380a9bd5

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_9d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegral
import Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_Relabel_intNum_map_rename_03f66fcd6074
import Theorems.hex_c7.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_intNum_projectiveSpace_3fbe2c0ead0a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
theorem _root_.solution (k₀ : K) (hk : ∀ a : K, a = k₀) {n : ℕ} (σ : ι k₀ ≃ Fin (n + 1)) (a : K → ℤ) (ha : a k₀ = 1) :
    NumbersDVR.intNum (ZMod p) (⊥ : Ideal (NumbersDVR.MRing ι (ZMod p))) (fun _ : Fin n => a) = 1 := by
  have h := FieldNumbers.Relabel.intNum_map_rename (F := ZMod p) (blockEquiv k₀ hk)
    (coordEquiv k₀ hk σ) (fun _ => rfl)
    (⊥ : Ideal (NumbersDVR.MRing (FieldNumbers.ProjIdx n) (ZMod p))) (fun _ : Fin n => a)
  rw [Ideal.map_bot] at h
  rw [h]
  have hb : (fun _ : Fin n => a ∘ blockEquiv k₀ hk) = fun _ : Fin n => (1 : Unit → ℤ) := by
    funext _ u
    exact ha
  rw [hb]
  exact FieldNumbers.intNum_projectiveSpace (ZMod p) n
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
