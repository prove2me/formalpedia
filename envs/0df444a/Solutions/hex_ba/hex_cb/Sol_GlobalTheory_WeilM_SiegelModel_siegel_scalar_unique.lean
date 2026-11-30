-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.siegel_scalar_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:18.921328+00:00
-- url     : https://prove2.me/submissions/efce28bc-97ba-4b82-a0ca-c4646a7b0c69

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_WeilM_SiegelModel_rho_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
omit [DecidableEq α]
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution {C : TestClass R} (hC : HasDiagForm C κ) {ψ : AddChar R ℂ} {ξ : E} {JA : Matrix α α E}
    {JB : Matrix β β E} {d : Darboux (symp c ξ JA JB) κ} {dd : Darboux (symp c ξ JA (dbl JB)) (κ ⊕ κ)}
    (h : IsDblCoord c ξ JA JB d dd) {χ χ' : Eˣ →* Circle} {om : UG c (dbl JB) →* Module.End ℂ ((κ ⊕ κ → R) → ℂ)}
    (h1 : SiegelRule c C ψ ξ JA (dbl JB) dd χ (diagCols β) om) (h2 : SiegelRule c C ψ ξ JA (dbl JB) dd χ' (diagCols β) om)
    (p : UG c (dbl JB)) (t : GL β E)
    (hp : ((p : GL (β ⊕ β) E) : Matrix (β ⊕ β) (β ⊕ β) E) * (diagCols β : Matrix (β ⊕ β) β E) =
      (diagCols β : Matrix (β ⊕ β) β E) * (t : Matrix β β E)) :
    χ (GeneralLinearGroup.det t) = χ' (GeneralLinearGroup.det t) := by
  obtain ⟨l, hl, ⟨φ, hφ, h0⟩, hi⟩ := hC
  have hi' := fun (z : Matrix α β E) φ hφ => hi φ hφ _ _ (rho_diag ψ h z φ)
  have e := (h1 l hl hi' p t hp φ hφ).symm.trans (h2 l hl hi' p t hp φ hφ)
  have hpos : ∀ u : Rˣ, (0 : ℝ) < C.modu u := fun u => by
    have : C.modu u * C.modu u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this))
  exact Circle.ext (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hpos _) _).ne')
    (mul_right_cancel₀ h0 e))
end GlobalTheory.WeilM.SiegelModel
