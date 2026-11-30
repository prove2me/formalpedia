-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellChar_diagPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:10.255411+00:00
-- url     : https://prove2.me/submissions/e30a6217-a2b3-438a-b61e-305af04016fa

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_43.hex_31.Thm_GroundTheory_Automorphic_Parabolic_cellChar_diagPow_eq_prod_zpow
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable (β γ w)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (ν : Fin n → ℤ) :
    cellChar F β γ w (diagPow F n ν) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => γ p.1 < γ p.2 ∧ β (w p.2) < β (w p.1)),
        ((Measures.modulus ((diagPow F n ν : Matrix (Fin n) (Fin n) F) p.1 p.1) /
          Measures.modulus ((diagPow F n ν : Matrix (Fin n) (Fin n) F) p.2 p.2) : ℝ≥0) : ℝ) := by
  rw [cellChar_diagPow_eq_prod_zpow]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [coe_diagPow, diagonal_apply_eq, diagonal_apply_eq, map_zpow₀, map_zpow₀, NNReal.coe_div,
    NNReal.coe_zpow, NNReal.coe_zpow, zpow_sub₀]
  exact_mod_cast Measures.modulus_ne_zero (Cartan.uniformizer_ne_zero F)
end GroundTheory.Automorphic.Parabolic
