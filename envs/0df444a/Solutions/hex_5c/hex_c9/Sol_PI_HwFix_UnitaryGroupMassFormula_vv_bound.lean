-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.vv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:06:57.273582+00:00
-- url     : https://prove2.me/submissions/497cd9dd-c0c8-43d0-a3e2-f87d29fcc479

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) :
    ∃ D : ℕ, ∀ F ∈ VV ℂ lam, ∀ k, D < k → weightedHomogeneousComponent (wt ι n) k F = 0 := by
  classical
  refine ⟨Finset.univ.sup fun i => (bVVfun ℂ lam i).support.sup (Finsupp.weight (wt ι n)), ?_⟩
  intro F hF k hk
  rw [← (bVVfun_spec ℂ lam).2] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    ext m
    rw [coeff_weightedHomogeneousComponent, coeff_zero]
    split_ifs with h
    · by_contra hc
      have h1 := Finset.le_sup (f := Finsupp.weight (wt ι n)) (mem_support_iff.mpr hc)
      have h2 := Finset.le_sup (f := fun i => (bVVfun ℂ lam i).support.sup (Finsupp.weight (wt ι n)))
        (Finset.mem_univ i)
      omega
    · rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]
end PI.HwFix.UnitaryGroupMassFormula
