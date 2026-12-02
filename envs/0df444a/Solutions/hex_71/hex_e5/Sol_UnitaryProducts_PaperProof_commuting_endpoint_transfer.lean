-- Prove2me | solution 1 for UnitaryProducts.PaperProof.commuting_endpoint_transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:16.761041+00:00
-- url     : https://prove2.me/submissions/b1e1d862-0cff-493c-a109-3892c4c0eaeb

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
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
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H : ℝ → 𝕄) (T : ℕ) (U P Q : 𝕄)
    (hH0 : (H 0).IsHermitian) (hH1 : (H 1).IsHermitian)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1)) :
    |‖(1 - Q) * (unitProduct H T).1 * P‖ - ‖(1 - Q) * U * P‖| ≤
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U‖ := by
  have htransfer := prop_transfer (U := U) (W := (unitProduct H T).1)
    hP hQ hP hQ (evol_mem_unitary hH1 (1 / 2))
    (evol_mem_unitary hH0 (-(1 / 2)))
    (commute_evol_right hQc (1 / 2)).symm
    (commute_evol_right hPc (-(1 / 2))).symm
  simpa only [sub_self, norm_zero, add_zero, mul_zero] using htransfer
end UnitaryProducts.PaperProof
