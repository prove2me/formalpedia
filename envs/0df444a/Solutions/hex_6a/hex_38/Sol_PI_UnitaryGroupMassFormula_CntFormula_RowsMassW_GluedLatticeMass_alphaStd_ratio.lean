-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.alphaStd_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:42:39.100005+00:00
-- url     : https://prove2.me/submissions/825897e7-bb36-401c-a96a-07dbd24c3ad0

import Mathlib
import Definitions.hex_f5.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanRankOneLine
import Definitions.hex_90.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GluedLatticeMassFormula
import Theorems.hex_e3.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_alphaStd_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3 GluedLatticeMass OrbitSumPf
open Formalism.L2.SG.Pf.Cnt (cMass)
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {k : ℕ} (hk : 1 ≤ k) :
    alphaStd K 𝔭 k / alphaStd K 𝔭 (k - 1) = 1 - etaF K F 𝔭 ^ k * (Ideal.absNorm 𝔭 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpos := alphaStd_pos hK hF h𝔭 j
  rw [Nat.add_sub_cancel]
  unfold alphaStd at hpos ⊢
  rw [Finset.prod_Icc_succ_top (by omega), mul_div_cancel_left₀ _ hpos.ne']
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
