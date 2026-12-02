-- Prove2me | solution 1 for UnitaryProducts.Prose.commute_intervalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:42.284963+00:00
-- url     : https://prove2.me/submissions/0311e5ee-04d8-45c1-8b7c-9e08bf0a6dd5

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_a6.hex_95.Thm_UnitaryProducts_mulL_apply
public import Theorems.hex_21.hex_60.Thm_UnitaryProducts_mulR_apply


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {K : ℝ → 𝕄} {a b : ℝ} {B : 𝕄}
    (hi : IntervalIntegrable K volume a b)
    (hc : ∀ t ∈ uIcc a b, Commute (K t) B) :
    Commute (∫ t in a..b, K t) B := by
  change (∫ t in a..b, K t) * B = B * ∫ t in a..b, K t
  rw [← mulR_apply, ← (mulR B).intervalIntegral_comp_comm hi,
    ← mulL_apply, ← (mulL B).intervalIntegral_comp_comm hi]
  exact intervalIntegral.integral_congr fun t ht ↦ (hc t ht).eq
end UnitaryProducts.Prose
