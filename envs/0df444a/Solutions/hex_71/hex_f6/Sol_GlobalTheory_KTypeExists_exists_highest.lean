-- Prove2me | solution 1 for GlobalTheory.KTypeExists.exists_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:24.070489+00:00
-- url     : https://prove2.me/submissions/6e64a99f-2dd9-4ebd-8d75-991c2f5daf27

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_84.hex_56.Thm_GlobalTheory_KTypeExists_exists_derived
import Theorems.hex_82.hex_38.Thm_GlobalTheory_KTypeExists_isWtOn_of_isWeightK
import Theorems.hex_2a.hex_9c.Thm_GlobalTheory_KTypeExists_isWeight_of_isWtOnK
import Theorems.hex_99.hex_e9.Thm_GlobalTheory_KTypeExists_stable_of_derivedK
import Theorems.hex_2c.hex_03.Thm_GlobalTheory_KTypeExists_cdom_of_mem_kSpan
import Theorems.hex_3e.hex_9d.Thm_Formalism_REAL_highestWeightExists_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)}
namespace GlobalTheory.KTypeExists
theorem _root_.solution [FiniteDimensional ℂ W] [Nontrivial W] (hs : SmoothOnGV ε π) (h1 : π 1 = 1)
    (hK : ∀ k ∈ Kset ε, ∀ x, inUJ ε x → π (k * x) = π k * π x) (hiso : ∀ g ∈ Kset ε, ∀ v, ‖π g v‖ = ‖v‖)
    (hirr : ∀ S : Submodule ℂ W, IsKStableOn ε π S → S = ⊥ ∨ S = ⊤) :
    ∃ Λ : Fin n → ℝ, (∃ v, v ≠ 0 ∧ IsWtOn (Kset ε) π Λ v) ∧
      ∀ (μ : Fin n → ℝ) (v : W), v ≠ 0 → IsWtOn (Kset ε) π μ v → CDom ε μ Λ := by
  obtain ⟨E, hr, hk, hE⟩ := exists_derived hs h1 hK hiso
  obtain ⟨x, -, hx, Λ, hΛ⟩ := highestWeightExists_holds W n ε E ⊤ inferInstance hr hk (fun _ _ _ _ _ => trivial) top_ne_bot
  have hxm : x ∈ kSpan ε E x := Submodule.mem_sInf.2 fun S hS => hS.1
  have hst : KStable ε E (kSpan ε E x) := fun a b hab y hy =>
    Submodule.mem_sInf.2 fun S hS => hS.2 a b hab y (Submodule.mem_sInf.1 hy S hS)
  have htop : kSpan ε E x = ⊤ := by
    rcases hirr _ (stable_of_derivedK h1 hK E hE _ hst) with h | h
    · rw [h] at hxm
      exact absurd hxm hx
    · exact h
  exact ⟨Λ, ⟨x, hx, isWtOn_of_isWeightK h1 hK E hE Λ x hΛ.1⟩, fun μ v hv hw =>
    cdom_of_mem_kSpan E Λ μ x v hr hk hΛ (htop ▸ trivial) hv (isWeight_of_isWtOnK E hE μ v hw)⟩
end GlobalTheory.KTypeExists
