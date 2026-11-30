-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutChain_maDens_cons_comp_3e4f7e4fd8e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:08:13.840432+00:00
-- url     : https://prove2.me/submissions/f690c8e2-b838-4a80-863c-64234e66ffca

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Theorems.hex_ab.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_hessC_comp_551eff1ca1de
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp
import Theorems.hex_bb.hex_f6.Thm_ReciprocityTheory_AnForm_A_maDens_cons_eq
import Theorems.hex_78.hex_43.Thm_ReciprocityTheory_AnForm_A_mdisc_cons_smul_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutChain
namespace GroundTheory.Heights₂.Heights.SliceCutChain
theorem _root_.solution {D : ℕ} (ρ : ℝ → ℝ) (ψ : (Fin (D + 1) → ℂ) → ℝ)
    (Φ : Fin D → (Fin (D + 1) → ℂ) → ℝ) (y : Fin (D + 1) → ℂ)
    (hρ : ContDiffAt ℝ 2 ρ (ψ y)) (hψ : ContDiffAt ℝ 2 ψ y) :
    maDens (Fin.cons (fun w => ρ (ψ w)) Φ) y =
      deriv ρ (ψ y) * maDens (Fin.cons ψ Φ) y +
        deriv (deriv ρ) (ψ y) *
          (maDens (Fin.cons (fun w => ψ w ^ 2 / 2) Φ) y - ψ y * maDens (Fin.cons ψ Φ) y) := by
  rw [maDens_cons_eq, maDens_cons_eq, maDens_cons_eq, hessC_comp ρ ψ y hρ hψ, mdisc_cons_smul_add,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring
end GroundTheory.Heights₂.Heights.SliceCutChain
