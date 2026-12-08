-- Prove2me | solution 3 for GlobalTheory.ThFr.coe_int_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:06.370047+00:00
-- url     : https://prove2.me/submissions/2a02f5e4-6885-4ef6-81e2-7b02aaac33d6

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (ξ : Fin r → E)
variable {X bas ξ}
theorem solution (hξ : ξ ∈ X.Λ) (α : 𝓞 E) :
    ((α • (⟨ξ, hξ⟩ : X.Λ) : X.Λ) : Fin r → E) = (α : E) • ξ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
