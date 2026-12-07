-- Prove2me | solution 1 for GlobalTheory.Chain.LiftReg.Tame.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:14.767644+00:00
-- url     : https://prove2.me/submissions/6a4e7b88-4b45-4692-b2b0-f653abf2b3be

import Mathlib
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
import Theorems.hex_00.hex_46.Thm_GlobalTheory_Chain_LiftReg_Tame_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift
open scoped ENNReal NNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] {j : X →ₗ[ℂ] (WO V W → ℂ)} {r r' : ℕ} {S S' : X → X}
namespace GlobalTheory.Chain.LiftReg
namespace Tame
theorem _root_.solution (h : Tame ψ θ j r S) (h' : Tame ψ θ j r' S') : Tame ψ θ j (r + r') fun x => S (S' x) := by
  obtain ⟨c, hc⟩ := h.2
  obtain ⟨c', hc'⟩ := h'.2
  refine ⟨fun U x hx => h.1 U _ (h'.1 U x hx), c * c', fun μ 𝓕 d x hx => ?_⟩
  calc sobO ψ θ μ 𝓕 d (j (S (S' x))) ≤ c * sobO ψ θ μ 𝓕 (d + r) (j (S' x)) := hc μ 𝓕 d _ (h'.theta hx)
    _ ≤ c * (c' * sobO ψ θ μ 𝓕 (d + r + r') (j x)) := by gcongr; exact hc' μ 𝓕 (d + r) x hx
    _ = ((c * c' : ℝ≥0) : ℝ≥0∞) * sobO ψ θ μ 𝓕 (d + (r + r')) (j x) := by
      rw [ENNReal.coe_mul, mul_assoc, Nat.add_assoc]
end Tame
end GlobalTheory.Chain.LiftReg
