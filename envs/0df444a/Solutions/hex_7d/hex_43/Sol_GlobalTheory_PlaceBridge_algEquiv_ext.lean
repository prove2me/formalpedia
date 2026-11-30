-- Prove2me | solution 1 for GlobalTheory.PlaceBridge.algEquiv_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:00.272871+00:00
-- url     : https://prove2.me/submissions/ae8b4e57-4706-410b-a792-68b8baf9bb45

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_bf.hex_88.Thm_GlobalTheory_PlaceBridge_norm_algEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PlaceBridge
theorem _root_.solution {Ω : Type} [Field Ω] {j : Ω →+* PadicAlgCl l} (hd : DenseRange j)
    {τ τ' : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l} (h : ∀ x, τ (j x) = τ' (j x)) : τ = τ' := by
  have hc : ∀ σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l, Continuous σ := fun σ =>
    (AddMonoidHomClass.isometry_of_norm σ (norm_algEquiv σ)).continuous
  exact AlgEquiv.ext (congrFun (hd.equalizer (hc τ) (hc τ') (funext h)))
end GlobalTheory.PlaceBridge
