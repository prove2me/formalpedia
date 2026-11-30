-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.BoxSum.exists_crt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:32:31.686062+00:00
-- url     : https://prove2.me/submissions/947b43e6-d50e-4361-a1d9-ac0a8a47b9cc

import Definitions.hex_00.hex_d6.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_TendstoSumCoset
import Definitions.hex_36.hex_26.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_TendstoSumPeriodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter Topology
open scoped Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.BoxSum
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
namespace Formalism.HermitianLattices.Ext.L3.BoxSum
theorem _root_.solution {b 𝔞 : Ideal (𝓞 F)} (hco : b ⊔ 𝔞 = ⊤) (x₀ : 𝓞 F) (c : 𝓞 F ⧸ 𝔞) :
    ∃ x : 𝓞 F, x - x₀ ∈ b ∧ Ideal.Quotient.mk 𝔞 x = c := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 : (1 : 𝓞 F) ∈ b ⊔ 𝔞 := by rw [hco]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  refine ⟨x₀ * v + y * u, ?_, ?_⟩
  · have e : x₀ * v + y * u - x₀ = (y - x₀) * u := by linear_combination x₀ * huv
    rw [e]
    exact b.mul_mem_left _ hu
  · rw [Ideal.Quotient.eq]
    have e : x₀ * v + y * u - y = (x₀ - y) * v := by linear_combination y * huv
    rw [e]
    exact 𝔞.mul_mem_left _ hv
end Formalism.HermitianLattices.Ext.L3.BoxSum
