-- Prove2me | solution 1 for GlobalTheory.CapKilled.mem_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:06.967289+00:00
-- url     : https://prove2.me/submissions/4b908eb5-e94b-48aa-8321-764eaf67f003

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_77.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMaps
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Theorems.hex_ba.hex_ec.Thm_GlobalTheory_CapKilled_mem_killed
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_CuspMult_mem_killed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
open GlobalTheory GlobalTheory.CapKilled
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CapKilled
theorem _root_.solution {L : Subgroup (GL (Fin a) (Af E))} {W : Submodule ℂ (Kinf E a → ℂ)}
    {q : (E →+* ℂ) → ℂ → Polynomial ℂ} {ψ : Sm E a} :
    ψ ∈ space E a L W q ↔ (∀ γ g, ψ.1 (ratGL E a γ * g) = ψ.1 g) ∧ (∀ k ∈ L, finRep E a k ψ = ψ) ∧
      (∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k ψ).1 g) ∈ W) ∧
      (∀ τ u, Polynomial.aeval (cap τ u) (q τ u) ψ = 0) ∧ ψ ∈ tame E a := by
  rw [space, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_inf, mem_killed]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
end GlobalTheory.CapKilled
