-- Prove2me | solution 1 for UnitaryProducts.PaperProof.commuting_family_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:03.335665+00:00
-- url     : https://prove2.me/submissions/1199d8df-ee11-4b36-9a23-73e5cc17c163

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H Hd : ℝ → 𝕄)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Commute (H s) (Hd s) := by
  have hleft : HasDerivWithinAt (fun t ↦ H s * H t) (H s * Hd s) (Icc 0 1) s := by
    simpa using (hd s hs).const_mul (H s)
  have hright : HasDerivWithinAt (fun t ↦ H t * H s) (Hd s * H s) (Icc 0 1) s := by
    simpa using (hd s hs).mul_const (H s)
  have hright' : HasDerivWithinAt (fun t ↦ H s * H t) (Hd s * H s) (Icc 0 1) s :=
    hright.congr (fun t ht ↦ (hcomm s hs t ht).eq) rfl
  exact (hleft.derivWithin (uniqueDiffOn_Icc_zero_one s hs)).symm.trans
    (hright'.derivWithin (uniqueDiffOn_Icc_zero_one s hs))
end UnitaryProducts.PaperProof
