-- Prove2me | solution 1 for GlobalTheory.Ex.UnitNorm.pow_s_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:09:36.747761+00:00
-- url     : https://prove2.me/submissions/fe1a4624-9d63-48f1-aaec-23cb9e3e9bec

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Ex_UnitNorm_cubN_mem
import Theorems.hex_cc.hex_73.Thm_GlobalTheory_Ex_NumD_Gt_pow_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
variable {C : Type} [NormedField C]
variable (N : NumD C) (hθ : ∀ x y u, N.θ x y u ∈ oneU C) (hσ : ∀ x, N.σ x ∈ oneU C) (hψ : ∀ χ, N.ψ χ ∈ oneU C)
include hθ
namespace GlobalTheory.Ex.UnitNorm
theorem _root_.solution {g : N.Gt} {χ : N.X} (k : ℕ) (h : g.s χ ∈ oneU C) : (g ^ k).s χ ∈ oneU C := by
  rw [eq_div_iff_mul_eq'.2 (g.pow_s k χ)]
  exact div_mem (pow_mem h k) (cubN_mem N hθ _ _ _ _)
end GlobalTheory.Ex.UnitNorm
