-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.tendsto_rf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:02:44.936146+00:00
-- url     : https://prove2.me/submissions/1866d219-cd7b-4a18-9798-bf2b19c68dd7

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.UG GlobalTheory.UnRep.SplitRep
variable {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution [TopologicalSpace A] [IsTopologicalRing A] (hσ : Continuous σ) (P : Matrix (Fin n) (Fin n) A)
    (hP : P * P = P) (hJ : cT σ P * J = J * P) {a : ℕ → A} (ha : ∀ k, a k * σ (a k) = 1) {a₀ : A}
    (ha₀ : a₀ * σ a₀ = 1) (h : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun k => rf σ J P hP hJ (a k) (ha k)) atTop (𝓝 (rf σ J P hP hJ a₀ ha₀)) := by
  have hc : Continuous fun x : A => (1 : Matrix (Fin n) (Fin n) A) + (x - 1) • P := by fun_prop
  exact tendsto_UJ σ J ((hc.tendsto _).comp h) (((hc.comp hσ).tendsto _).comp h)
end GlobalTheory.SplitCharTrivial
