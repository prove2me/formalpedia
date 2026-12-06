-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.Fhw.Kf_fRaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:39.331278+00:00
-- url     : https://prove2.me/submissions/96c9ef22-e468-42b7-84bb-372e020b1787

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Pf_diff
import Theorems.hex_23.hex_74.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Qf_diff
import Theorems.hex_cd.hex_af.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Eu_mul
import Theorems.hex_9a.hex_40.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Qf_kill
import Theorems.hex_2f.hex_aa.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Kf_apply
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_c5.hex_ac.Thm_GlobalTheory_CompanionTheory_RmHol_GelCoef_Eu_congr_germ
import Theorems.hex_c9.hex_6a.Thm_GlobalTheory_CompanionTheory_RmHol_GelCoef_Eu_of_differentiableAt
import Theorems.hex_09.hex_ad.Thm_GlobalTheory_CompanionTheory_RmHol_isOpen_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.Fhw
theorem _root_.solution {d y : Fin n → ℤ} (hd : ∀ j : Fin n, (j : ℕ) + 1 < n → 0 ≤ d j) (F : SmF n)
    (hF : ∀ x ∈ GLs n, F.1 x = Pf d x * Qf y x) (a b : Fin n) {g : Mat n} (hg : g ∈ GLs n) :
    (Kf a b F).1 g = fderiv ℂ (Pf d) g (g * Matrix.single a b 1) * Qf y g := by
  have hc := Pf_diff hd hg
  have hP := hc.restrictScalars ℝ
  have hQ := Qf_diff y hg
  have e : F.1 =ᶠ[nhds g] fun x => Pf d x * Qf y x := by
    filter_upwards [GlobalTheory.CompanionTheory.RmHol.isOpen_GLs.mem_nhds hg] with x hx using hF x hx
  have hk := Qf_kill y hg a b
  have h1 := GlobalTheory.CompanionTheory.RmHol.GelCoef.Eu_of_differentiableAt hc a b
  have h2 := GlobalTheory.CompanionTheory.RmHol.GelCoef.Eu_of_differentiableAt hc b a
  rw [Kf_apply _ _ _ hg, GlobalTheory.CompanionTheory.RmHol.GelCoef.Eu_congr_germ e, GlobalTheory.CompanionTheory.RmHol.GelCoef.Eu_congr_germ e,
    Eu_mul hP hQ, Eu_mul hP hQ, h1.1, h2.2]
  linear_combination Pf d g * hk
end GlobalTheory.CompanionTheory.ModelS.Fhw
