-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__log_degree_bounds_1f52c7053500
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:24.353161+00:00
-- url     : https://prove2.me/submissions/e9f14e55-184e-4943-9dd7-275037bed8e0

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A : ℝ} (hH : Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) :
    0 ≤ Real.logb 2 D.R.f ∧ Real.logb 2 D.R.f ≤ 3 / 2 * (A * (D.R.rS : ℝ) ^ 2) ∧
      cF D.R.f = 2 + Real.logb 2 D.R.f := by
  obtain ⟨⟨hS, -, -⟩, -, -, -, -, -, hl, -⟩ := hH
  obtain ⟨-, -, hmf, -⟩ := hS
  have hm := D.R.two_le_m
  have hf1 : 1 ≤ D.R.f := by
    have : 1 ≤ D.R.m ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hf : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf1
  have h2 := Real.log_two_gt_d9
  have hlf := Real.log_nonneg hf
  have hb : Real.logb 2 D.R.f ≤ 3 / 2 * Real.log D.R.f := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨Real.logb_nonneg one_lt_two hf, by linarith, ?_⟩
  unfold cF lg2f
  rw [Real.logb_mul (by norm_num) (ne_of_gt (by linarith)), Real.logb_self_eq_one one_lt_two]
  ring
end Formalism.MainNotions.BridgeLemma₂
